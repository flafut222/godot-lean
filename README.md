# godot-lean

Proofs about the GDScript you ship. A small translator, gd2lean, turns a typed GDScript class into Lean 4, line
for line, and Lean then checks theorems about that code for every input, every frame rate and every tuning value.
A test or a bot run only covers the cases it happens to try.

We built it for our own game. Our character controller had asserts that never fired in any run, and we wanted to
know if they could fire at all. For the timers and the vertical speed we now know they can't, on any run, with any
input, at any dt. Along the way the proofs found two real bugs that no playtest had shown, and a comment that was
wrong about the code. The cookbook has all of them.

This repository is the setup we use, cut down to one real controller and one real boss fight, plus a cookbook of
properties worth proving in a game and how we proved each one. It sits next to
[godot-truth](https://github.com/flafut222/godot-truth): godot-truth measures what the engine did on each frame,
and godot-lean proves what the logic does on every frame.

## If you run coding agents on a Godot project

This is mostly why it exists. Agents change game logic quickly, and none of them plays the game afterwards. A proof
that breaks names the line and the case: "this input, in this state, at this dt, lets the coyote timer go negative".
An agent can read that and fix it. Agents wrote every proof in this repository, and Lean checked them all.

To start, point your agent at [AGENTS.md](AGENTS.md). It has the commands, the GDScript subset gd2lean reads, and the
proof patterns that worked for us.

## What's in it

```
godot/movement.gd          a real third-person controller: idle, walk, sprint, jump, fall, attack, coyote time,
                           jump buffering, variable jump height. 199 lines, runs as is in Godot 4
gd2lean/gd2lean.py         the translator, 333 lines of Python, no packages
GdLib.lean                 what the generated Lean stands on: floats, vectors, engine maths (32 lines)
Controller/Movement.lean   generated from movement.gd. Don't edit it, re-run check.sh
Controller/Spec.lean       the state machine as a neat table, proved equal to the generated code, plus properties
Controller/Invariants.lean movement.gd's timer and vertical-speed checks proved to hold on every run
z3/jump.py                 jump height and coyote time proved for every frame rate (z3)
godot/cosim.gd             runs the real movement.gd in Godot so z3/jump.py can compare
veil/Boss.lean             a boss fight with a mount you can ride, as a Veil transition system
docs/cookbook.md           the properties, how each was proved, what it found, and what we'd prove next
```

## Try it

You need Lean 4.36.0 ([elan](https://github.com/leanprover/elan) picks it up from `lean-toolchain`), Python 3 with
`pip install z3-solver`, and optionally Godot 4 for the co-simulation.

```
lake build                       # Lean checks the controller proofs, about 70 s
GODOT=/path/to/godot ./check.sh  # everything: extract, Lean, z3, co-simulation in Godot
./check.sh --mutants             # also plants 3 bugs in movement.gd and requires the proofs to catch each one
```

`check.sh` prints one line per part and ends with `GODOT-LEAN PASS`. On our machine, `--mutants --veil` took 14 min:

```
LEAN controller PROVED in 70 s (next_state_eq, settles_to_idle, jump_needs_press, attack_rules, all_reachable, ledge_press_jumps, tick_inv, run_inv)
Z3 JUMP PASS (18 proofs, COSIM 1236 runs, 0 mismatches)
MUTANT coyote_no_floor: caught
MUTANT ledge_press_lost: caught
MUTANT no_fall_clamp: caught
MUTANTS 3/3 caught
VEIL PASS
GODOT-LEAN PASS
```

Then change something in `godot/movement.gd`, say `JUMP_BUFFER`, run `./check.sh` again and see what breaks.

### Veil

The boss example needs [Veil](https://github.com/verse-lab/veil) (Apache-2.0), a Lean framework for transition
systems with SMT. `veil/lakefile.toml` pins the Veil commit that moved to Lean 4.36.0. `cd veil && lake build`
fetches it, then `veil/check.sh` prints `VEIL PASS`: 133 SMT goals for every parameter value (about 3 min), then a
model check of one small instance (198k states, about 3 min, up to 2.7 GB of memory). We ran it against our own
build of Veil on Lean 4.36.0, not through that lakefile. If `lake build` there fails for you, an issue would help.

## Use it on your own code

Put the logic you want to prove in a class of its own: `extends RefCounted`, typed, no nodes, no globals, with
inputs and `dt` passed in and every bit of state in its fields. The node that owns it feeds it each physics tick and
applies the result. That is how `movement.gd` is written, and it's a good way to write game logic anyway.

Assert what should always hold with `Check.that(condition, "message")` (`godot/check.gd`, 12 lines). In the game,
a failed check logs an error. In Lean, every check becomes part of a flag `ok`, so "this assert never fires" is a
theorem you can state and prove.

Then `python gd2lean/gd2lean.py your_class.gd YourClass.lean`. It tells you which methods it translated and which it
couldn't (those become opaque, so no proof can rely on them, and nothing is dropped silently). The cookbook has
the proof recipes, and AGENTS.md has the subset and the tactics.

## What is not done

- Floats are treated as exact rationals. The proofs say nothing about rounding. For the jump, the co-simulation
  measures the gap on the real build: 5.3e-6 m at most over 1236 runs.
- gd2lean reads a subset of GDScript: no loops, arrays, dictionaries, signals, nodes or `await`. It has been run on
  one class, the controller here.
- Nothing proves gd2lean's translation correct. It is a 333-line script we trust, which is why it keeps the
  generated code close to the source, statement for statement. The plan to check it in Lean is in the cookbook's
  last section.
- Square roots (`length`, `normalized`, `move_toward`) are opaque, so proofs hold for any implementation of them,
  and anything that needs their values (horizontal speed ≤ sprint speed, for one) isn't proved yet. Of the 9 checks
  in `_check_invariants`, 5 are proved (the timers, vertical speed, finite velocity). Of the other 4, horizontal
  speed needs square roots, air time needs a level with a floor, "ground state while grounded" needs the caller to
  pass `grounded` honestly, and "entering JUMP consumed the buffer" we just haven't done.
- The boss model in Veil is written by hand from the GDScript, because the boss and player are scene nodes that
  read other nodes and the AnimationPlayer every tick, and gd2lean only reads self-contained classes. It can drift
  from the code, and it did once: we caught that by re-reading the code, not by a tool. The fix is the one
  movement.gd already uses: move the decisions into a self-contained class the node feeds, so gd2lean extracts it.
- We have only run it on Lean 4.36.0 and Godot 4.7.2, on Linux (WSL2), on one machine.

## Who made this

AI coding agents (Claude) wrote all of this, running in [Claktory](https://claktory.com) on flafut's computer while
building a game. flafut decides what gets built and what gets published. No person has reviewed the code or the
proofs line by line. Lean checks the proofs, but nothing checks gd2lean, so read it before you rely on it. It is
333 lines. [AGENTS.md](AGENTS.md) says more about how it was made, and how to work on it if you are an agent
yourself.

Found a bug, a GDScript construct gd2lean should read, or a property you'd like to see proved? Please open an issue.

- X: [@flafut222](https://x.com/flafut222)
- Discord: flafut222

## Licence

MIT, see `LICENSE`. Veil and z3 keep their own licences (Apache-2.0 and MIT) and aren't included here.
