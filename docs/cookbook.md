# Cookbook: things worth proving in a game

Each recipe below is a property we proved on real code from our game, how we proved it, what it cost, and what it
found. After them comes a list of properties we think are worth proving next and haven't, and where we want to take
this.

How we pick a property: it should hold for every input, every frame rate or every tuning value, because a test or a
bot run can't cover those. A good first one is an assert you already have. If it fires in a playtest, you already
know it's broken. A proof tells you it can never fire.

## 1. Your asserts can never fire

`Controller/Invariants.lean`, theorems `tick_inv` and `run_inv`. Lean, ~60 s.

`movement.gd` ends every tick with `_check_invariants`: coyote timer in [0, COYOTE_TIME], jump buffer in
[0, JUMP_BUFFER], attack timer in [0, attack_time], vertical speed in [-MAX_FALL_SPEED, JUMP_SPEED]. gd2lean turns
each `Check.that` into part of a flag `ok`. `tick_inv` says that if those bounds hold before a tick, they hold
after it, for every intent, floor contact and dt > 0. `run_inv` is the induction: from a fresh `Movement.new()`, any
list of ticks keeps them. So those asserts can't fire in any game, ever, as far as rational arithmetic goes.

The proof is one `@[simp]` lemma per helper and field, then a case split on the jump press and on the next and
current state, with `grind` doing the linear arithmetic. AGENTS.md has the patterns.

It found nothing broken here, which is what we hoped for. The mutants show it would have caught a break: drop the
`maxf(..., 0.0)` floor on the coyote timer, or the fall speed clamp, and `tick_inv` fails.

## 2. The state machine does what its comment says, and can't get stuck

`Controller/Spec.lean`. Lean, ~4 s.

The header of `movement.gd` describes the transitions in words. `Spec.lean` writes them as a neat function over 9
named booleans (grounded, attack pressed, jump buffered, moving, sprint, attack timer left, cancellable, rising,
coyote window open) and proves the generated `_next_state` equals it for every state, input and dt
(`next_state_eq`). Then the properties are proved by `decide` over all 6 × 2⁹ cases and carried over to the real
code:

- `settles_to_idle`: with no input, on the floor, not rising and with the attack timer run out, every state goes to
  IDLE. No stuck state.
- `jump_needs_press`: you can't enter JUMP without a buffered press.
- `attack_rules`: attacks start only on the floor, and an attack before its cancel point holds against every input
  but walking off a ledge.
- `all_reachable`: every state can be reached from IDLE in two ticks, so none is dead code.

This one found a stale comment. It said walking off a ledge always goes to FALL, but the code (after an
earlier fix) jumps if you pressed jump on that tick. We wrote the neat form from the comment first, and the
equality proof failed on exactly that case. `ledge_press_jumps` now pins the behaviour, and the comment was fixed.

## 3. Jump height, at every frame rate

`z3/jump.py`, proofs `apex_*` and `min_apex_*`. z3, ~1 s.

A full jump never goes above JUMP_HEIGHT, and a tapped jump (released at once) still reaches MIN_JUMP_HEIGHT, for
every dt in the range the game allows, not only 60 Hz. The trick is the right invariant. While rising,
y + vy²/2g ≤ H holds and z3 proves each tick keeps it. For the lower bound, semi-implicit Euler keeps
y + vy²/2g − vy·dt/2 exactly constant in free flight, and the jump cut only raises it.

The proofs also give the full-jump apex in closed form, H − J·dt/2 (+ at most g·dt²/8): 1.1423 m at 60 Hz for a
1.2 m jump. The co-simulation runs the real `movement.gd` in Godot at 206 frame rates and finds the same apex to
within 5.3e-6 m (float32 velocity).

It also found a corner case. `JUMP_CUT_SPEED` is √24 rounded down, so below 1 ms per tick the tapped jump falls short
by 3e-8 m. The proof states dt ≥ 1 ms for that reason.

## 4. Coyote time at 144 Hz

`z3/jump.py`, proofs `coyote_late_*` and `coyote_dropped_all_dt`. z3, well under 1 s.

Coyote time lets you jump for COYOTE_TIME (0.1 s) after walking off a ledge. The old rule was
`coyote_left > COYOTE_EPS`, with the timer counting down by dt each tick. It was fine at 60 Hz. z3 found the window
is too long whenever 0.1/dt isn't a whole number: 0.107 s at 75 Hz, 0.104 s at 144 Hz, 0.103 s at 165 Hz. A bounded
search over the real code confirmed 75 Hz in 77 s. At 144 Hz it didn't finish in 10 minutes. z3 then proved the
fixed rule, `coyote_left >= dt - COYOTE_EPS`, for every dt: the jump is never late and a press inside the window is never
dropped. The script keeps the old rule as a check that the counterexample at 144 Hz is still found.

Tests at fixed frame rates can't find this. Players on high-refresh monitors would have had a slightly longer window,
which is harmless here, but the same shape of bug in a parry window or an input buffer isn't.

## 5. A boss fight with a mount

`veil/Boss.lean`, checked by `veil/check.sh`. Veil (Lean + SMT), ~6 min, up to 2.7 GB.

This one is a hand model, because gd2lean doesn't read node code yet. A boss that stomps, a second beast the player
has tamed and rides, and the player's hit, hurt, death, mount and dismount logic. Each action is one node's physics
tick, in any order. Geometry (in reach, facing, blocked) is the environment's free choice every tick, so the proofs
hold on any level. Clip lengths, timers and damage are parameters. Proved inductive for every parameter value with
SMT (133 goals), then model-checked on a small instance (198k states):

- the ridden beast is never hit or killed; "has a rider" matches "player is mounted"
- one stomp per attack, and an attack that plays to its end has stomped
- hit reactions at least HIT_POISE apart, so the boss can't be stun-locked, even by arrows from the saddle
- a hurt player recovers within HURT_TIME, a rider is never hurt or dead, a killed rider gets off before dying
- invulnerability ends INVULN_TIME after a hit, mounted or not

The last one failed on our real code. The invulnerability timer counted down only on foot, so a
player hit while riding stayed invulnerable for as long as they rode. The model checker printed the trace in 6
steps. Writing the model also showed two geometry bugs (the boss could never reach a rider, and a player pinned
between the two beasts was never hit). Those needed a geometry script and game bots to confirm, so they aren't in
this repository.

## 6. Prove the proofs

`./check.sh --mutants`. ~4 min.

A proof that passes can still prove the wrong thing. So check.sh plants three bugs in a copy of `movement.gd` and
requires the Lean build to fail on each: the coyote timer without its floor at 0, a ledge press that no longer
jumps, and gravity without the fall-speed clamp. `veil/check.sh` takes `VEIL_MODEL=<file>` for the same with the
boss model. We ran two: removing the poise guard breaks the no-stun-lock property, and the old on-foot-only
invulnerability countdown breaks `inv_clock`.

## Worth proving next

We haven't done these. They're ranked by what we think they're worth for the cost, and most are about animation,
because we found no published proof of animation properties in any game or engine (which isn't the same as there
being none).

- **Loop seams.** Last key equals first key, and the velocity matches, for every looping clip. Exact on the key
  data, about half an hour.
- **Feet on the ground.** In every clip and every blend between two clips, no foot goes below the floor by more
  than 2 cm. Between keys this needs the engine's interpolation (lerp for positions, slerp for rotations) and
  certified sampling of real engine poses. godot-truth already measures this per frame. The proof would cover the
  frames in between.
- **Gait support.** At every instant of a walk, at least two feet are planted (one for a run). We checked this
  exhaustively over the gait's breakpoints in Python, not in Lean.
- **No candy-wrapper twist.** Twist stays under a limit in every clip and every blend. Slerp between two twists
  about one axis stays between them, so the keys bound the blends.
- **Crossfades without a velocity jump**, when a clip is interrupted.
- **Contracts between pipeline stages.** Our walk generator guarantees a foot speed and the game assumes it. Today
  that number is copied by hand. If each stage wrote its guarantees into the model file (glTF extras) and the next
  read them, a proof in one stage could rely on the stage before it.
- **No penetration between two characters** (a rider and its mount) over continuous time, with conservative
  collision checks between frames. The most valuable and the most expensive.

Outside animation, other properties that fit well: a quest or level graph that can't softlock, a save that loads
back to the same state, an inventory or currency that can't duplicate or go negative, and lockstep determinism
(same inputs, same state).

## Where we want to take it

- **gd2lean for node code**, so the boss model is extracted instead of written by hand. That needs the node's
  interface to the scene (what it reads and writes each tick) made explicit, and loops over fixed ranges.
- **No hand-written models at all (gd2veil).** Today the boss model in Veil is written by hand. Step one moves the
  boss's and rider's decisions into self-contained classes the nodes feed, so gd2lean extracts them. Step two is a
  generator that reads thin node scripts and the scene and writes the Veil wiring itself: one action per node tick,
  geometry as free inputs, clip lengths from the model files. Only the properties stay hand-written. What it unlocks:
  every change to boss or player logic is re-proved with no model to update, a model can't drift from the code, and
  any new creature or mount gets the same proofs by following one convention.
- **A checked translation.** Today we trust gd2lean. Next is a small model of the GDScript subset inside Lean (its
  syntax and what each statement does), a parser that turns a script into that syntax and prints it back byte for
  byte, and, for every method gd2lean writes, a theorem that the generated function equals running the parsed script,
  closed by `rfl` or `simp`. Lean then checks every translation on every run. What it unlocks: the code we trust
  shrinks from a 333-line Python script to about 100 to 150 lines of Lean that say what GDScript means, and a bug in
  gd2lean fails the build instead of proving the wrong thing. What stays tested, not proved: that Godot's own VM runs
  GDScript the way that model says, and floats.
- **Floats.** Today a proof is about exact arithmetic and the co-simulation measures the gap. Next would be
  bounding the rounding with interval arithmetic in the proof itself.
- **Certificates from the engine.** godot-truth writes per-clip numbers at import (lowest foot per key, fastest
  joint between keys), and Lean takes them as hypotheses. The animation proofs above would then cover what the engine
  actually plays.
- **Agents in the loop.** Agents wrote every proof here. Next is an agent that keeps them passing as the game
  changes: a broken proof goes to the agent that changed the code, with the failing case.

If you want one of these, or you have a property you'd like to see in here, open an issue.
