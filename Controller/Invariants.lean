import Controller.Spec
/-! movement.gd's TigerStyle assertions (`_check_invariants`) as theorems about the shipped code: if they hold
before a tick, they hold after it, for every intent, floor contact and every dt in (0, DT_MAX]. So, by induction from
`Movement.new()`, those `Check.that` lines can never fire. Exact real arithmetic (F = Rat); float rounding is the
trusted gap. Two checks are out of scope and say why below. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Movement (State)

/-- The invariant the code asserts (velocity, timers), plus `attack_time` in bounds (`set_attack_time` asserts it). -/
structure MInv (m : Movement) : Prop where
  b0 : 0 ≤ m.buffer_left
  b1 : m.buffer_left ≤ Movement.JUMP_BUFFER
  c0 : 0 ≤ m.coyote_left
  c1 : m.coyote_left ≤ Movement.COYOTE_TIME
  a0 : 0 ≤ m.attack_left
  a1 : m.attack_left ≤ m.attack_time
  t0 : Movement.ATTACK_TIME_MIN ≤ m.attack_time
  v0 : -Movement.MAX_FALL_SPEED ≤ m.velocity.y
  v1 : m.velocity.y ≤ Movement.JUMP_SPEED

theorem inv_new : MInv ({} : Movement) := by
  constructor <;> simp [Movement.JUMP_BUFFER, Movement.COYOTE_TIME, Movement.ATTACK_TIME_DEFAULT,
    Movement.ATTACK_TIME_MIN, Movement.MAX_FALL_SPEED, Movement.JUMP_SPEED, Vec3.zero] <;> grind

/-! What each helper does to the fields the invariant reads (simp lemmas, proved from the generated code). -/
section fields
variable (m : Movement) (i : Movement.Intent) (w : Vec3) (g : Bool) (dt : F) (s fr : State)

@[simp] theorem sv_vy : (m._step_velocity i w g dt).velocity.y = (if m.state = .JUMP ∨ m.state = .FALL ∨ g = false
    then maxf (m.velocity.y - Movement.GRAVITY * dt) (-Movement.MAX_FALL_SPEED) else 0) := by
  cases g <;> cases hs : m.state <;> simp [Movement._step_velocity, hs, Id.run, pure, bind] <;> grind
@[simp] theorem sv_b : (m._step_velocity i w g dt).buffer_left = m.buffer_left := by
  cases hs : m.state <;> simp [Movement._step_velocity, hs, Id.run, pure, bind] <;> split <;> rfl
@[simp] theorem sv_c : (m._step_velocity i w g dt).coyote_left = m.coyote_left := by
  cases hs : m.state <;> simp [Movement._step_velocity, hs, Id.run, pure, bind] <;> split <;> rfl
@[simp] theorem sv_a : (m._step_velocity i w g dt).attack_left = m.attack_left := by
  cases hs : m.state <;> simp [Movement._step_velocity, hs, Id.run, pure, bind] <;> split <;> rfl
@[simp] theorem sv_t : (m._step_velocity i w g dt).attack_time = m.attack_time := by
  cases hs : m.state <;> simp [Movement._step_velocity, hs, Id.run, pure, bind] <;> split <;> rfl
@[simp] theorem sv_s : (m._step_velocity i w g dt).state = m.state := by
  cases hs : m.state <;> simp [Movement._step_velocity, hs, Id.run, pure, bind] <;> split <;> rfl

@[simp] theorem en_b : (m._enter s fr).buffer_left = (if s = .JUMP then 0 else m.buffer_left) := by
  cases s <;> simp [Movement._enter, Id.run, pure, bind] <;> grind
@[simp] theorem en_vy : (m._enter s fr).velocity.y = (if s = .JUMP then Movement.JUMP_SPEED else m.velocity.y) := by
  cases s <;> simp [Movement._enter, Id.run, pure, bind]
@[simp] theorem en_a : (m._enter s fr).attack_left = (if s = .ATTACK then m.attack_time else m.attack_left) := by
  cases s <;> simp [Movement._enter, Id.run, pure, bind]
@[simp] theorem en_c : (m._enter s fr).coyote_left =
    (if s = .FALL then (if fr != .JUMP then Movement.COYOTE_TIME else 0) else m.coyote_left) := by
  cases s <;> simp [Movement._enter, Id.run, pure, bind] <;> grind
@[simp] theorem en_t : (m._enter s fr).attack_time = m.attack_time := by
  cases s <;> simp [Movement._enter, Id.run, pure, bind]
@[simp] theorem en_s : (m._enter s fr).state = m.state := by
  cases s <;> simp [Movement._enter, Id.run, pure, bind]

theorem ci : m._check_invariants g = { m with ok := (m._check_invariants g).ok } := by
  simp [Movement._check_invariants, Id.run, pure, bind]
@[simp] theorem ci_b : (m._check_invariants g).buffer_left = m.buffer_left := by rw [ci]
@[simp] theorem ci_c : (m._check_invariants g).coyote_left = m.coyote_left := by rw [ci]
@[simp] theorem ci_a : (m._check_invariants g).attack_left = m.attack_left := by rw [ci]
@[simp] theorem ci_t : (m._check_invariants g).attack_time = m.attack_time := by rw [ci]
@[simp] theorem ci_vy : (m._check_invariants g).velocity.y = m.velocity.y := by rw [ci]
end fields

theorem maxf_ge (a b : F) : b ≤ maxf a b := by unfold maxf; split <;> grind
theorem maxf_le (a b c : F) (ha : a ≤ c) (hb : b ≤ c) : maxf a b ≤ c := by unfold maxf; split <;> grind

set_option maxHeartbeats 10000000 in
/-- The tick preserves every asserted bound, for every dt in (0, DT_MAX]. -/
theorem tick_inv (m : Movement) (i : Movement.Intent) (w : Vec3) (g : Bool) (dt : F)
    (h : MInv m) (hdt : 0 < dt) : MInv (m.tick i w g dt) := by
  obtain ⟨b0, b1, c0, c1, a0, a1, t0, v0, v1⟩ := h
  have JB : (0 : F) ≤ Movement.JUMP_BUFFER := by unfold Movement.JUMP_BUFFER; grind
  have JS : (0 : F) ≤ Movement.JUMP_SPEED := by unfold Movement.JUMP_SPEED; grind
  have MF : (0 : F) ≤ Movement.MAX_FALL_SPEED := by unfold Movement.MAX_FALL_SPEED; grind
  have G : (0 : F) ≤ Movement.GRAVITY := by unfold Movement.GRAVITY; grind
  have CT : (0 : F) ≤ Movement.COYOTE_TIME := by unfold Movement.COYOTE_TIME; grind
  have TM : (0 : F) ≤ Movement.ATTACK_TIME_MIN := by unfold Movement.ATTACK_TIME_MIN; grind
  constructor
  all_goals simp only [Movement.tick, Id.run, pure, bind, next_state_eq, apply_ite Movement.buffer_left,
    apply_ite Movement.coyote_left, apply_ite Movement.attack_left, apply_ite Movement.attack_time,
    apply_ite Movement.velocity, apply_ite Vec3.y, ci_b, ci_c, ci_a, ci_t, ci_vy, sv_vy, sv_b, sv_c, sv_a, sv_t, sv_s,
    en_b, en_vy, en_a, en_c, en_t, en_s]
  all_goals
    cases hj : i.jump <;> simp only [hj, ite_true, ite_false, Bool.false_eq_true] <;>
      generalize next _ _ = s' <;> cases s' <;> cases hs : m.state <;> simp [hs] <;>
      (try simp only [Movement.JUMP_CUT_SPEED, Movement.JUMP_SPEED, Movement.MAX_FALL_SPEED, Movement.GRAVITY,
        Movement.JUMP_BUFFER, Movement.COYOTE_TIME, Movement.ATTACK_TIME_MIN] at *) <;> grind [maxf]

/-- Any run from `Movement.new()`: every tick with dt > 0, any inputs, any floor contact. -/
def run (m : Movement) : List (Movement.Intent × Vec3 × Bool × F) → Movement
  | [] => m
  | (i, w, g, dt) :: rest => run (m.tick i w g dt) rest

/-- The asserted bounds hold after every run, so these `Check.that` lines in movement.gd can never fire: velocity.y
in [-MAX_FALL_SPEED, JUMP_SPEED], attack/coyote/buffer timers in range. (Out of scope: horizontal speed ≤ SPRINT_SPEED
rests on the engine's move_toward, opaque here; air_time ≤ AIR_TIME_MAX depends on the level having a floor.) -/
theorem run_inv (steps : List (Movement.Intent × Vec3 × Bool × F)) (hdt : ∀ s ∈ steps, 0 < s.2.2.2) :
    MInv (run {} steps) := by
  suffices ∀ m, MInv m → MInv (run m steps) from this _ inv_new
  induction steps with
  | nil => intro m h; exact h
  | cons s rest ih =>
    intro m h
    obtain ⟨i, w, g, dt⟩ := s
    exact ih (fun s hs => hdt s (List.mem_cons_of_mem _ hs)) _
      (tick_inv m i w g dt h (hdt _ List.mem_cons_self))
