#!/usr/bin/env bash
# Veil check of the boss fight + mount (Boss.lean). Two passes:
# 1) SMT: every safety property and invariant is inductive for ALL parameter values (clip lengths, timers, damage);
# 2) an interpreted model check on one small instance, which prints the first violating trace if there is one.
# Prints VEIL PASS, or VEIL FAIL with the properties that broke. Needs Veil built (see README.md "Veil").
# usage: veil/check.sh [out_dir]     LEAN: how to run lean on a file with Veil on its path (default: lake env lean)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); model=${VEIL_MODEL:-$here/Boss.lean}
out=$(realpath -m "${1:-$here/../out/veil}"); mkdir -p "$out"
LEAN=${LEAN:-"lake env lean"}
sed '/^set_option veil.violationIsError false in$/,/^#model_check.*$/d' "$model" >"$out/BossSmt.lean"
sed 's/^#check_invariants$//' "$model" >"$out/BossMc.lean"
(cd "$here" && $LEAN "$out/BossSmt.lean" >"$out/smt.log" 2>&1 || true; $LEAN "$out/BossMc.lean" >"$out/mc.log" 2>&1 || true)
bad=$(grep -oE '^ +[A-Za-z_]+ \.\.\. ❌' "$out/smt.log" | awk '{print $1}' | sort -u | paste -sd, || true)
viol=$(grep -oE 'violates: [A-Za-z_]+' "$out/mc.log" | cut -d' ' -f2 | sort -u | paste -sd, || true)
errs=$(grep -E 'error: (\(deterministic\)|unexpected|unknown)' "$out/smt.log" "$out/mc.log" | head -1 || true)
if [ -z "$bad$viol$errs" ] && grep -q 'No violation' "$out/mc.log"; then echo "VEIL PASS"; else
  echo "VEIL FAIL not inductive: ${bad:--}; model check violates: ${viol:--}; ${errs:+elab error: $errs} (logs $out)"; exit 1; fi
