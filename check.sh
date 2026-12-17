#!/usr/bin/env bash
# Runs every proof in this repository against the GDScript in godot/ and prints one line per part, then
# GODOT-LEAN PASS or GODOT-LEAN FAIL.
#   1. gd2lean extracts godot/movement.gd into Controller/Movement.lean (it must match the committed file)
#   2. lake build: Lean checks the controller proofs (Controller/Spec.lean, Controller/Invariants.lean)
#   3. z3/jump.py: jump height and coyote time for every frame rate, plus a co-simulation against Godot if GODOT is set
#   --mutants  also plants 3 bugs in a copy of movement.gd and requires the Lean proofs to reject each one
#   --veil     also runs veil/check.sh (the boss + mount model; needs Veil, see README.md)
# env: GODOT (path to a Godot 4 binary, optional), PYTHON (with z3-solver), LAKE (default lake), LEAN for veil/check.sh
set -euo pipefail
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
LAKE=${LAKE:-lake}
mkdir -p out
fail=0

extract() { "$PY" gd2lean/gd2lean.py "$1" Controller/Movement.lean | tail -1; }
build() { $LAKE build >out/lake.log 2>&1 && ! grep -q "declaration uses 'sorry'" out/lake.log; }

cp Controller/Movement.lean out/Movement.committed.lean
extract godot/movement.gd >out/extract.log
if ! cmp -s Controller/Movement.lean out/Movement.committed.lean; then
  echo "EXTRACT changed Controller/Movement.lean: godot/movement.gd changed since it was generated (commit the new file)"
fi
t0=$(date +%s)
if build; then echo "LEAN controller PROVED in $(( $(date +%s) - t0 )) s (next_state_eq, settles_to_idle, jump_needs_press, attack_rules, all_reachable, ledge_press_jumps, tick_inv, run_inv)"
else echo "LEAN controller FAILED: $(grep -m1 -E 'error' out/lake.log | cut -c1-160) (out/lake.log)"; fail=1; fi

if [ -n "${GODOT:-}" ]; then
  "$GODOT" --headless --path godot --import >out/import.log 2>&1 || true
  "$GODOT" --headless --path godot -s res://cosim.gd -- --n=200 >out/cosim.log 2>&1
  grep -E '^(APEX|COYOTE) ' out/cosim.log >out/cosim.txt
  "$PY" z3/jump.py --cosim out/cosim.txt >out/z3.log || true
else
  "$PY" z3/jump.py >out/z3.log || true
fi
echo "$(tail -1 out/z3.log) ($(grep -c PROVED out/z3.log) proofs$( [ -n "${GODOT:-}" ] && echo ", $(grep -m1 -o '^COSIM [0-9]* runs, [0-9]* mismatches' out/z3.log)" || echo ', no co-sim: set GODOT'))"
grep -q 'PASS$' out/z3.log || fail=1

if [ "${1:-}" = --mutants ] || [ "${2:-}" = --mutants ]; then
  caught=0; total=0
  while IFS='|' read -r name from to; do
    total=$((total + 1))
    sed "s/$from/$to/" godot/movement.gd >out/movement_mutant.gd
    if cmp -s godot/movement.gd out/movement_mutant.gd; then echo "MUTANT $name: pattern not found"; continue; fi
    extract out/movement_mutant.gd >/dev/null
    if build; then echo "MUTANT $name: NOT CAUGHT"; fail=1
    else caught=$((caught + 1)); echo "MUTANT $name: caught ($(grep -m1 -oE 'error: [^ :]+\.lean:[0-9]+' out/lake.log | cut -c8-))"; fi
  done <<'EOF'
coyote_no_floor|coyote_left = maxf(coyote_left - dt, 0.0) if|coyote_left = (coyote_left - dt) if
ledge_press_lost|return State.JUMP if buffer_left > 0.0 else State.FALL|return State.FALL
no_fall_clamp|vy = maxf(vy - GRAVITY \* dt, -MAX_FALL_SPEED)|vy = vy - GRAVITY * dt
EOF
  cp out/Movement.committed.lean Controller/Movement.lean
  build >/dev/null || true
  echo "MUTANTS $caught/$total caught"
fi

if [ "${1:-}" = --veil ] || [ "${2:-}" = --veil ]; then
  veil/check.sh out/veil || fail=1
fi

[ $fail = 0 ] && echo "GODOT-LEAN PASS" || { echo "GODOT-LEAN FAIL"; exit 1; }
