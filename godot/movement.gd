class_name Movement
extends RefCounted
## The character's movement model: an explicit state machine plus kinematics.
## Pure: no engine nodes, no globals. Inputs are an Intent, the floor contact and dt;
## everything it remembers lives in this object. The player node feeds it and applies the velocity.
## Kept small and explicit so it can be checked formally by proofs and by bot runs.
##
## Transitions (evaluated once per physics tick, before the velocity update):
##   IDLE/WALK/SPRINT --!grounded--> FALL (coyote_left = COYOTE_TIME), or JUMP when a press is buffered
##   IDLE/WALK/SPRINT --attack--> ATTACK (attack_left = attack_time)
##   IDLE/WALK/SPRINT --jump buffered--> JUMP (vy = JUMP_SPEED)
##   IDLE/WALK/SPRINT --> ground_choice(intent)
##   ATTACK --!grounded--> FALL;  ATTACK --attack_left <= 0--> jump buffered ? JUMP : ground_choice
##   ATTACK --after ATTACK_CANCEL_AT of attack_time, move or jump buffered--> JUMP or ground_choice
##   JUMP --vy <= 0--> FALL  (grounded with vy <= 0 --> ground_choice)
##   FALL --jump buffered and coyote_left > 0--> JUMP;  FALL --grounded--> ground_choice
## "jump buffered": jump was pressed within the last JUMP_BUFFER s (buffer_left > 0); entering
## JUMP consumes it, so a press makes at most one jump. Variable height: releasing jump while
## rising faster than JUMP_CUT_SPEED cuts vy to JUMP_CUT_SPEED (apex >= MIN_JUMP_HEIGHT).
## Every state leaves without input: ATTACK by its timer, JUMP by gravity, FALL by landing.

enum State { IDLE, WALK, SPRINT, JUMP, FALL, ATTACK }
const STATE_NAMES: PackedStringArray = ["idle", "walk", "sprint", "jump", "fall", "attack"]

const WALK_SPEED := 1.6          # m/s
const SPRINT_SPEED := 6.0        # m/s
const GROUND_ACCEL := 40.0       # m/s^2 toward the target horizontal velocity
const AIR_ACCEL := 10.0          # m/s^2, steering in the air
const GRAVITY := 20.0            # m/s^2
const JUMP_HEIGHT := 1.2         # m, apex above takeoff
const JUMP_SPEED := 6.928203     # m/s = sqrt(2 * GRAVITY * JUMP_HEIGHT)
const MAX_FALL_SPEED := 40.0     # m/s
const COYOTE_TIME := 0.1         # s after leaving a ledge during which jump still works
const COYOTE_EPS := 1e-6         # float residue of COYOTE_TIME - n*dt must not extend the window
const JUMP_BUFFER := 0.12        # s a jump press is remembered before landing
const MIN_JUMP_HEIGHT := 0.6     # m, apex of a tapped jump
const JUMP_CUT_SPEED := 4.89898  # m/s = sqrt(2 * GRAVITY * MIN_JUMP_HEIGHT)
const ATTACK_CANCEL_AT := 0.8     # fraction of attack_time after which move/jump regains control
                                 # (~2x the hit at 40%; Elden Ring 1H light attacks: move-cancel ~2.1x hit)
const ATTACK_TIME_DEFAULT := 0.7 # s, replaced by the attack clip's length
const ATTACK_TIME_MIN := 0.2
const ATTACK_TIME_MAX := 2.0
const AIR_TIME_MAX := 4.0        # s; longer airborne means we fell out of the world
const MOVE_DEADZONE := 0.2
const DT_MAX := 0.1


## One tick of player intent. move: x = right, y = forward, length <= 1.
class Intent:
	var move: Vector2 = Vector2.ZERO
	var sprint: bool = false
	var jump: bool = false    # pressed this tick (edge)
	var jump_held: bool = false
	var attack: bool = false  # pressed this tick (edge)


var state: State = State.IDLE
var velocity: Vector3 = Vector3.ZERO
var attack_time: float = ATTACK_TIME_DEFAULT
var attack_left: float = 0.0
var coyote_left: float = 0.0
var buffer_left: float = 0.0
var air_time: float = 0.0
var air_speed: float = WALK_SPEED  # horizontal speed cap carried through a jump
var ticks_in_state: int = 0


func _init() -> void:
	Check.that(absf(JUMP_SPEED * JUMP_SPEED - 2.0 * GRAVITY * JUMP_HEIGHT) < 1e-3, "JUMP_SPEED matches JUMP_HEIGHT")
	Check.that(absf(JUMP_CUT_SPEED * JUMP_CUT_SPEED - 2.0 * GRAVITY * MIN_JUMP_HEIGHT) < 1e-3, "JUMP_CUT_SPEED matches MIN_JUMP_HEIGHT")
	Check.that(JUMP_CUT_SPEED < JUMP_SPEED and JUMP_BUFFER < 2.0 * JUMP_CUT_SPEED / GRAVITY, "jump constants ordered")


func set_attack_time(seconds: float) -> void:
	Check.that(seconds >= ATTACK_TIME_MIN and seconds <= ATTACK_TIME_MAX, "attack time in bounds: %f" % seconds)
	attack_time = clampf(seconds, ATTACK_TIME_MIN, ATTACK_TIME_MAX)


func state_name() -> String:
	return STATE_NAMES[state]


## wish_dir: world-space horizontal direction of intent.move (length <= 1), already camera-relative.
func tick(intent: Intent, wish_dir: Vector3, grounded: bool, dt: float) -> void:
	Check.that(dt > 0.0 and dt <= DT_MAX, "dt in (0, %f]: %f" % [DT_MAX, dt])
	Check.that(intent.move.length() <= 1.0 + 1e-4, "intent.move length <= 1")
	Check.that(absf(wish_dir.y) < 1e-4 and wish_dir.length() <= 1.0 + 1e-4, "wish_dir horizontal, length <= 1")

	if intent.jump:
		buffer_left = JUMP_BUFFER
	var before := state
	state = _next_state(intent, grounded, dt)
	if state != before:
		_enter(state, before)
		ticks_in_state = 0
	else:
		ticks_in_state += 1
	_step_velocity(intent, wish_dir, grounded, dt)
	if state == State.JUMP and not intent.jump_held and velocity.y > JUMP_CUT_SPEED:
		velocity.y = JUMP_CUT_SPEED

	attack_left = maxf(attack_left - dt, 0.0) if state == State.ATTACK else 0.0
	coyote_left = maxf(coyote_left - dt, 0.0) if state == State.FALL else 0.0
	buffer_left = maxf(buffer_left - dt, 0.0)
	air_time = air_time + dt if state == State.JUMP or state == State.FALL else 0.0
	_check_invariants(grounded)


func _ground_choice(intent: Intent) -> State:
	if intent.move.length() <= MOVE_DEADZONE:
		return State.IDLE
	return State.SPRINT if intent.sprint else State.WALK


func _next_state(intent: Intent, grounded: bool, dt: float) -> State:
	match state:
		State.IDLE, State.WALK, State.SPRINT:
			if not grounded:
				# A press on the tick we leave the ledge still jumps.
				return State.JUMP if buffer_left > 0.0 else State.FALL
			if intent.attack:
				return State.ATTACK
			if buffer_left > 0.0:
				return State.JUMP
			return _ground_choice(intent)
		State.ATTACK:
			if not grounded:
				return State.FALL
			var cancellable := attack_left <= attack_time * (1.0 - ATTACK_CANCEL_AT)
			if attack_left > 0.0 and not (cancellable and (buffer_left > 0.0 or intent.move.length() > MOVE_DEADZONE)):
				return State.ATTACK
			if buffer_left > 0.0:
				return State.JUMP
			return _ground_choice(intent)
		State.JUMP:
			if velocity.y > 0.0:
				return State.JUMP
			return _ground_choice(intent) if grounded else State.FALL
		State.FALL:
			if grounded:
				return _ground_choice(intent)
			# Rate-proof window: the jump lands within COYOTE_TIME for every dt.
			if buffer_left > 0.0 and coyote_left >= dt - COYOTE_EPS:
				return State.JUMP
			return State.FALL
	Check.that(false, "unknown state %d" % state)
	return State.FALL


func _enter(s: State, from: State) -> void:
	match s:
		State.ATTACK:
			attack_left = attack_time
		State.JUMP:
			velocity.y = JUMP_SPEED
			buffer_left = 0.0
			air_speed = maxf(Vector2(velocity.x, velocity.z).length(), WALK_SPEED)
		State.FALL:
			# Coyote time only when walking off a ledge, not at a jump's apex.
			coyote_left = COYOTE_TIME if from != State.JUMP else 0.0
			air_speed = maxf(Vector2(velocity.x, velocity.z).length(), WALK_SPEED)


func _step_velocity(intent: Intent, wish_dir: Vector3, grounded: bool, dt: float) -> void:
	var h := Vector3(velocity.x, 0.0, velocity.z)
	var target := Vector3.ZERO
	var accel := GROUND_ACCEL
	match state:
		State.WALK:
			target = wish_dir.normalized() * WALK_SPEED
		State.SPRINT:
			target = wish_dir.normalized() * SPRINT_SPEED
		State.JUMP, State.FALL:
			target = wish_dir * air_speed
			accel = AIR_ACCEL
		_:
			target = Vector3.ZERO  # IDLE and ATTACK stand still
	h = h.move_toward(target, accel * dt)
	var vy := velocity.y
	if state == State.JUMP or state == State.FALL or not grounded:
		vy = maxf(vy - GRAVITY * dt, -MAX_FALL_SPEED)
	else:
		vy = 0.0
	velocity = Vector3(h.x, vy, h.z)


func _check_invariants(grounded: bool) -> void:
	var hs := Vector2(velocity.x, velocity.z).length()
	Check.that(is_finite(velocity.x) and is_finite(velocity.y) and is_finite(velocity.z), "velocity finite")
	Check.that(hs <= SPRINT_SPEED + 1e-3, "horizontal speed <= sprint: %f" % hs)
	Check.that(velocity.y <= JUMP_SPEED + 1e-3 and velocity.y >= -MAX_FALL_SPEED - 1e-3, "vertical speed in bounds: %f" % velocity.y)
	Check.that(attack_left >= 0.0 and attack_left <= attack_time, "attack timer in [0, attack_time]")
	Check.that(coyote_left >= 0.0 and coyote_left <= COYOTE_TIME, "coyote timer in [0, COYOTE_TIME]")
	Check.that(buffer_left >= 0.0 and buffer_left <= JUMP_BUFFER, "jump buffer in [0, JUMP_BUFFER]")
	Check.that(state != State.JUMP or ticks_in_state > 0 or buffer_left == 0.0, "entering JUMP consumed the buffer")
	Check.that(air_time <= AIR_TIME_MAX, "airborne %.2f s > %.2f s: fell out of the world?" % [air_time, AIR_TIME_MAX])
	var on_ground_state := state == State.IDLE or state == State.WALK or state == State.SPRINT or state == State.ATTACK
	Check.that(not on_ground_state or grounded, "ground state %s while not grounded" % state_name())
