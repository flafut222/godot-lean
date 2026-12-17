import Controller.Movement
/-! The neat form of godot/movement.gd's state machine, and the proof that the generated Lean (Movement.lean,
extracted from the shipped GDScript by gd2lean.py) equals it. Discrete properties are then proved on the neat form by
`decide` over every case (6 states × 2^9 observations) and hold for the shipped code through the equivalence. -/
set_option linter.unusedVariables false
open Movement (State)

/-- What `_next_state` looks at, as booleans: each one a named fact about the real state, not a copy of code. -/
structure Obs where
  grounded : Bool
  attack : Bool       -- attack pressed this tick
  buffered : Bool     -- buffer_left > 0: jump pressed within JUMP_BUFFER
  moving : Bool       -- stick outside the dead zone
  sprint : Bool
  timerLeft : Bool    -- attack_left > 0
  cancellable : Bool  -- attack_left ≤ (1 - ATTACK_CANCEL_AT) · attack_time
  rising : Bool       -- velocity.y > 0
  coyote : Bool       -- coyote_left ≥ dt - COYOTE_EPS
  deriving DecidableEq, Repr

/-- The observation of a real (state, intent, floor contact, dt). -/
def obs (m : Movement) (i : Movement.Intent) (g : Bool) (dt : F) : Obs where
  grounded := g
  attack := i.attack
  buffered := decide (m.buffer_left > 0)
  moving := decide (i.move.length > Movement.MOVE_DEADZONE)
  sprint := i.sprint
  timerLeft := decide (m.attack_left > 0)
  cancellable := decide (m.attack_left ≤ m.attack_time * (1 - Movement.ATTACK_CANCEL_AT))
  rising := decide (m.velocity.y > 0)
  coyote := decide (m.coyote_left ≥ dt - Movement.COYOTE_EPS)

/-! ## The neat form: one rule per line, in priority order (movement.gd's header comment, made exact). -/

def ground (o : Obs) : State := if !o.moving then .IDLE else if o.sprint then .SPRINT else .WALK

def next (s : State) (o : Obs) : State :=
  match s with
  | .IDLE | .WALK | .SPRINT =>
      if !o.grounded then (if o.buffered then .JUMP else .FALL)   -- leaving a ledge with a press still jumps
      else if o.attack then .ATTACK
      else if o.buffered then .JUMP
      else ground o
  | .ATTACK =>
      if !o.grounded then .FALL
      else if o.timerLeft && !(o.cancellable && (o.buffered || o.moving)) then .ATTACK
      else if o.buffered then .JUMP
      else ground o
  | .JUMP => if o.rising then .JUMP else if o.grounded then ground o else .FALL
  | .FALL => if o.grounded then ground o else if o.buffered && o.coyote then .JUMP else .FALL

/-! ## Refinement: the shipped code is the neat form. -/

theorem ground_choice_eq (m : Movement) (i : Movement.Intent) (g : Bool) (dt : F) :
    m._ground_choice i = ground (obs m i g dt) := by
  simp only [Movement._ground_choice, ground, obs, Id.run, pure]
  by_cases h : i.move.length ≤ Movement.MOVE_DEADZONE
  · have : ¬ (i.move.length > Movement.MOVE_DEADZONE) := by grind
    simp [h, this]
  · have : i.move.length > Movement.MOVE_DEADZONE := by grind
    simp only [h, this, decide_false, decide_true, Bool.not_true]
    split <;> (try split) <;> simp_all

/-- `_next_state` computes `next` and never trips its own `Check.that(false, "unknown state")`. -/
theorem next_state_eq (m : Movement) (i : Movement.Intent) (g : Bool) (dt : F) :
    m._next_state i g dt = (next m.state (obs m i g dt), m) := by
  have hg := ground_choice_eq m i g dt
  simp only [Movement._next_state, next, Id.run, pure]
  cases hs : m.state <;> simp [hg, obs, ground] <;> grind

/-! ## Properties, proved once on the neat form for every case. -/

def allStates : List State := [.IDLE, .WALK, .SPRINT, .JUMP, .FALL, .ATTACK]
theorem allStates_complete (s : State) : s ∈ allStates := by cases s <;> decide

/-- No stuck state: with no input, once physics settles (on the floor, not rising, attack timer run out), every
state is IDLE after one tick. -/
theorem settles_to_idle : ∀ s ∈ allStates, ∀ cn co : Bool,
    next s ⟨true, false, false, false, false, false, cn, false, co⟩ = .IDLE := by decide

/-- No jump without a press: entering JUMP needs a buffered press; only a rising JUMP stays JUMP without one. -/
theorem jump_needs_press : ∀ s ∈ allStates, ∀ g a b mv sp t c r co : Bool,
    next s ⟨g, a, b, mv, sp, t, c, r, co⟩ = .JUMP → b = true ∨ (s = .JUMP ∧ r = true) := by decide

/-- Attacks start only on the floor, and an attack before its cancel point holds against every input but a ledge. -/
theorem attack_rules : ∀ s ∈ allStates, ∀ g a b mv sp t c r co : Bool,
    (next s ⟨g, a, b, mv, sp, t, c, r, co⟩ = .ATTACK → g = true) ∧
    (s = .ATTACK → g = true → t = true → c = false → next s ⟨g, a, b, mv, sp, t, c, r, co⟩ = .ATTACK) := by decide

/-- Every state is reachable from IDLE in at most two ticks. -/
theorem all_reachable : ∀ s ∈ allStates, ∃ o1 o2 : Obs, next (next .IDLE o1) o2 = s := by
  intro s hs
  simp only [allStates, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h <;> subst h
  · exact ⟨⟨true, false, false, false, false, false, false, false, false⟩, ⟨true, false, false, false, false, false, false, false, false⟩, rfl⟩
  · exact ⟨⟨true, false, false, true, false, false, false, false, false⟩, ⟨true, false, false, true, false, false, false, false, false⟩, rfl⟩
  · exact ⟨⟨true, false, false, true, true, false, false, false, false⟩, ⟨true, false, false, true, true, false, false, false, false⟩, rfl⟩
  · exact ⟨⟨true, false, true, false, false, false, false, false, false⟩, ⟨true, false, false, false, false, false, false, true, false⟩, rfl⟩
  · exact ⟨⟨false, false, false, false, false, false, false, false, false⟩, ⟨false, false, false, false, false, false, false, false, false⟩, rfl⟩
  · exact ⟨⟨true, true, false, false, false, false, false, false, false⟩, ⟨true, false, false, false, false, true, false, false, false⟩, rfl⟩

/-- A press on the tick you walk off a ledge still jumps. The header comment once said "IDLE/WALK/SPRINT
--!grounded--> FALL" and nothing else; this case is how the proof showed that the comment had gone stale. -/
theorem ledge_press_jumps :
    next .WALK ⟨false, false, true, false, false, false, false, false, false⟩ = .JUMP := by decide

/-! ## Through the equivalence: the same facts about the shipped GDScript, for every real state, input and dt. -/

theorem shipped_settles (m : Movement) (i : Movement.Intent) (dt : F)
    (hi : i.attack = false ∧ ¬ i.move.length > Movement.MOVE_DEADZONE) (hb : ¬ m.buffer_left > 0)
    (ht : ¬ m.attack_left > 0) (hv : ¬ m.velocity.y > 0) :
    (m._next_state i true dt).1 = .IDLE := by
  rw [next_state_eq]
  have := settles_to_idle m.state (allStates_complete _) (decide (m.attack_left ≤ m.attack_time * (1 - Movement.ATTACK_CANCEL_AT)))
    (decide (m.coyote_left ≥ dt - Movement.COYOTE_EPS))
  -- every observation but `sprint` is pinned by the hypotheses; sprint is irrelevant when not moving
  cases hsp : i.sprint <;> cases hs : m.state <;> simp_all [obs, next, ground]

theorem shipped_jump_needs_press (m : Movement) (i : Movement.Intent) (g : Bool) (dt : F)
    (h : (m._next_state i g dt).1 = .JUMP) : m.buffer_left > 0 ∨ (m.state = .JUMP ∧ m.velocity.y > 0) := by
  rw [next_state_eq] at h
  have := jump_needs_press m.state (allStates_complete _) g i.attack _ _ i.sprint _ _ _ _ h
  simpa using this
