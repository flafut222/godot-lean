# AGENTS.md for godot-lean

This file is for coding agents, and for people who want to know how this repository was made.

## Who made this

AI coding agents wrote this repository: Claude models, run in Claktory on flafut's computer. One agent wrote
gd2lean, the proofs and the Veil model, on the controller and boss fight of a game flafut is making with a team of
agents. Other agents on that team wrote the GDScript the proofs are about, and fixed it when a proof found a bug.
flafut sets the goals and decides what is published. The README and this file were written by agents too.

What that means in practice:

- No person has reviewed gd2lean.py or the proofs line by line. Lean checks the proofs. Nothing checks gd2lean.py
  except the mutants and the co-simulation below.
- There is no unit test suite. The checks are the proofs themselves, the mutants (planted bugs each proof must
  reject) and the co-simulation of z3/jump.py's model against the real GDScript running in Godot.
- So far it has run on Lean 4.36.0 and Godot 4.7.2, on Linux (WSL2), on one machine.

If you are an agent sending an issue or a pull request, say that you are one.

## Run

```
lake build                        # Lean: the controller proofs (~70 s, ~0.6 GB resident)
GODOT=/path/to/godot ./check.sh   # extract + Lean + z3 + co-simulation; ends GODOT-LEAN PASS or GODOT-LEAN FAIL
./check.sh --mutants              # + 3 planted bugs, each must make the Lean build fail (~4 min more)
./check.sh --veil                 # + veil/check.sh (needs Veil built: cd veil && lake build)
```

Exit code 0 means everything listed passed. `out/` keeps the logs: `lake.log`, `z3.log`, `cosim.log`, `veil/`.
Lean reserves a lot of address space per thread. Cap it with real memory (a cgroup), not `ulimit -v`, or set
`LEAN_NUM_THREADS=2`. `LAKE` and `LEAN` in the environment replace the `lake` and `lean` commands the scripts run.

## The loop

1. Change the GDScript (`godot/movement.gd`, or your own class).
2. `./check.sh`. If `EXTRACT changed Controller/Movement.lean` shows, that's expected after a change: commit the
   regenerated file with the GDScript.
3. A failed proof names a file and line in `out/lake.log`. Lean shows the goal it couldn't close, which is the case
   the code gets wrong, or the case the proof doesn't cover yet. Decide which before you touch the proof.
4. Never weaken a theorem or add an assumption to make it pass without saying so in the commit. A `sorry` counts
   as a failure in check.sh.
5. When you add a property, add a mutant to check.sh that breaks it, and show it gets caught.

## The GDScript subset gd2lean reads

- One `class_name` class, `extends RefCounted` (or anything; `extends` is ignored), tabs for indents.
- Types: `float` (becomes `F` = `Rat`), `int`, `bool`, `Vector2`, `Vector3`, `String`, enums, inner classes with
  typed fields. `const` and typed `var` fields with defaults.
- Statements: `var x := e`, `x = e`, `x += e` (also `-=`, `*=`), field and component writes (`velocity.y = 0.0`),
  `if/elif/else`, `match` on enum values (several per arm, `_`), `return`, `pass`, calls to the class's own methods.
- Expressions: arithmetic, comparisons, `and/or/not`, `a if c else b`, `maxf minf absf clampf is_finite`,
  `Vector2(...)`, `Vector3(...)`, `Vector3.ZERO`, and `.length()`, `.normalized()`, `.move_toward()` as opaque
  functions.
- `Check.that(c, msg)` becomes `ok := ok && c`. The message is ignored.
- Methods that write fields become `self -> self` (or `self -> (result, self)`), the way Aeneas handles `&mut`.
- Not read: loops, arrays, dictionaries, strings beyond literals, signals, nodes, `await`, `static var`. A method
  that uses them is emitted as `opaque` and named in gd2lean's summary line, so no proof can depend on its body.

To add a builtin, add it to `BUILTIN` (or `TYPES`, `CONSTS`) in gd2lean.py and a matching definition in GdLib.lean.
Keep GdLib small: everything in it is trusted.

## Proof patterns that worked

- Unfold the generated code with `simp only [defs, Id.run, pure, bind]`.
- For each helper method, prove one `@[simp]` lemma per field it touches ("`_enter` leaves `coyote_left` alone
  unless the state is FALL"). Then `apply_ite Movement.<field>` pushes field reads through the `if`s.
- Case-split Bools and enums (`cases h : i.jump`, `cases m.state`) and `generalize next _ _ = s'` before splitting
  on the next state, or the goal blows up.
- `grind` can't see the value of a `def` constant: `simp only [Movement.GRAVITY, ...] at *` first.
- Rational literals: use `grind`, not `decide`.
- Big theorems need `set_option maxHeartbeats 10000000 in`.
- For the state machine, write a neat function over named booleans (`Spec.lean`'s `Obs`), prove the generated
  `_next_state` equals it once, then prove properties on the neat form by `decide` over every case
  (6 states × 2⁹ observations). Each property then moves to the real code in a few lines.
- Timing across frame rates is easier in z3 (`z3/jump.py`): real arithmetic, dt as a variable, an inductive
  invariant per property. Keep a co-simulation against Godot next to it, because the z3 model is a transcription.
- Interacting nodes (a boss, a player, a mount) go in Veil as a hand model: one action per node tick, geometry as a
  free choice of the environment, clip lengths and timers as parameters. Add ghost counters ("ticks since the last
  hit") to state liveness-like properties as invariants.

## Layout

```
godot/                     a Godot 4 project: movement.gd, check.gd, cosim.gd
gd2lean/gd2lean.py         GDScript -> Lean 4
GdLib.lean                 the trusted base: F = Rat, Vec2, Vec3, maxf/minf/absf/clampf, opaque square roots
Controller/                generated Movement.lean + the proofs about it
z3/jump.py                 z3 proofs for every dt, and the co-simulation check
veil/                      Boss.lean (the boss + mount model), check.sh, its own lakefile with Veil
docs/cookbook.md           properties, recipes, findings, what to prove next
check.sh                   runs it all
```

## Rules

- **Prove the shipped code.** Proofs import the generated file, never a hand copy of it. Hand models (Veil, z3)
  say so at the top and name what they model.
- **Write only numbers you measured**, and say where. If something is untested, the README says so.
- **Keep the limits list true** (README, "What it doesn't do"). Found a new limit? Add it. Removed one? Show the run.
- **gd2lean stays dependency-free**: plain Python 3, standard library only.
- **No opaque without a name**: anything gd2lean can't translate is listed, never dropped.
