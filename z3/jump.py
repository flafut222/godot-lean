#!/usr/bin/env python3
"""SMT proofs of godot/movement.gd's vertical properties for every dt in (0, DT_MAX], not a few fixed rates.
Real arithmetic over a transcription of Movement.tick's vertical branch (gravity, fall clamp, jump cut, takeoff,
coyote timer); godot/cosim.gd checks the transcription against the real code at random dt.
Each line: PROOF <name> PROVED (negation unsat) | CEX <model> (negation sat).
usage: python z3/jump.py [--cosim cosim.txt]   (~5 s; needs z3-solver, MIT: pip install z3-solver).
       ./check.sh runs the co-simulation in Godot first and passes its output here.
"""
import re, sys
from fractions import Fraction
from pathlib import Path
from z3 import And, Bool, If, Implies, Int, Not, Or, Q, Real, RealVal, Solver, sat, unsat

src = Path(__file__).resolve().parent.parent / "godot/movement.gd"
consts = {m[0]: Fraction(m[1]) for m in re.findall(r"^const (\w+) := ([0-9.e-]+)", src.read_text(), re.M)}
K = {k: RealVal(str(v)) for k, v in consts.items()}  # exact decimals as written in movement.gd
g, J, C, H, HMIN = K["GRAVITY"], K["JUMP_SPEED"], K["JUMP_CUT_SPEED"], K["JUMP_HEIGHT"], K["MIN_JUMP_HEIGHT"]
MAXF, CT, CEPS, DTMAX = K["MAX_FALL_SPEED"], K["COYOTE_TIME"], K["COYOTE_EPS"], K["DT_MAX"]
ok = True


def prove(name, claim, *hyp):
    """claim holds for all values satisfying hyp: the negation is unsat."""
    global ok
    s = Solver()
    s.add(*hyp)
    s.add(Not(claim))
    r = s.check()
    if r == unsat:
        print(f"PROOF {name} PROVED")
        return True
    ok = False
    m = s.model() if r == sat else None
    print(f"PROOF {name} {'CEX ' + str(sorted(((d.name(), m[d]) for d in m.decls()), key=str)) if m else r}")
    return False


dt, y, vy = Real("dt"), Real("y"), Real("vy")
held, jump_state = Bool("held"), Bool("jump_state")
DT = And(dt > 0, dt <= DTMAX)


def flight(y, vy, jump_state, held):
    """One airborne tick of Movement.tick from (y, vy) after the previous tick: _next_state keeps JUMP while vy > 0;
    _step_velocity: vy = max(vy - g dt, -MAX_FALL); then the jump cut if JUMP and not held and vy > C; player moves y by vy dt."""
    v1 = If(vy - g * dt < -MAXF, -MAXF, vy - g * dt)
    v2 = If(And(jump_state, Not(held), v1 > C), C, v1)
    return y + v2 * dt, v2


def takeoff(held):
    """The JUMP entry tick: _enter sets vy = J, then gravity and the cut; y is measured from the takeoff point."""
    return flight(RealVal(0), J, True, held)

# ---- apex: height above takeoff never exceeds JUMP_HEIGHT, any dt. Inductive invariant: energy y + vy^2/2g <= H
# while rising, y <= H after.
def inv_hi(y, vy):
    return If(vy > 0, y + vy * vy / (2 * g) <= H, y <= H)

y0, v0 = takeoff(held)
prove("apex_init", inv_hi(y0, v0), DT)
y1, v1 = flight(y, vy, jump_state, held)
prove("apex_step", inv_hi(y1, v1), DT, inv_hi(y, vy), Implies(jump_state, vy > 0), Implies(vy > 0, jump_state))
prove("apex_bound", y <= H, inv_hi(y, vy))

# ---- min_apex: every jump rises >= MIN_JUMP_HEIGHT however early jump is released, any dt.
# Semi-implicit Euler conserves L = y + vy^2/2g - vy dt/2 exactly in free flight; the cut only raises it above HMIN.
def L(y, vy):
    return y + vy * vy / (2 * g) - vy * dt / 2

def inv_lo(y, vy):
    return Implies(vy > 0, And(L(y, vy) >= HMIN, y >= 0))

# JUMP_CUT_SPEED = 4.898979 is sqrt(24) rounded down, so C^2/2g = HMIN - 3e-8 and the cut tick's slack C dt/2 covers
# that only for dt > ~1.2e-8 s; the proofs take dt >= 1 ms (physics never runs above 1000 Hz).
DT_LO = And(dt >= Q(1, 1000), dt <= DTMAX)
prove("min_apex_init", inv_lo(y0, v0), DT_LO)
prove("min_apex_step", inv_lo(y1, v1), DT_LO, inv_lo(y, vy), vy > 0, jump_state)
# the last rising tick (vy > 0, next vy <= 0) holds the peak, and it is >= HMIN
prove("min_apex_peak", y >= HMIN, DT, inv_lo(y, vy), vy > 0, vy - g * dt <= 0)
prove("free_flight_conserves_L", Implies(Or(Not(jump_state), held, vy - g * dt <= C), L(y1, v1) == L(y, vy)),
      DT, vy - g * dt >= -MAXF)

# ---- coyote_late: a JUMP from FALL happens at most COYOTE_TIME after the last grounded tick (the window counts
# ticks since ground, this one included). FALL entered on airborne tick 0 sets coyote_left = CT, and each FALL tick
# subtracts dt (clamped at 0); on tick m >= 1 _next_state jumps iff buffer and coyote_left >= dt - COYOTE_EPS
# (the fix of the old `> COYOTE_EPS` rule, which was late at 75/144/165 Hz: z3 CEX m=7/14/16).
m = Int("m")
coyote_left = CT - m * dt  # >= dt - CEPS > 0 whenever the jump is allowed, so the clamp never bites
allowed = coyote_left >= dt - CEPS
window = (m + 1) * dt
prove("coyote_late_all_dt", Implies(allowed, window <= CT + CEPS), DT, m >= 1)
for hz in (30, 50, 60, 75, 90, 120, 144, 165, 240):
    prove(f"coyote_late_{hz}hz", Implies(allowed, window <= CT + CEPS), dt == Q(1, hz), m >= 1)
# The bug this caught: the old rule `coyote_left > COYOTE_EPS` gives a window longer than COYOTE_TIME whenever
# COYOTE_TIME / dt isn't a whole number. z3 must find the counterexample at 144 Hz, or the check has gone blind.
s_old = Solver()
s_old.add(dt == Q(1, 144), m >= 1, CT - m * dt > CEPS, Not(window <= CT + CEPS))
if s_old.check() == sat:
    print(f"PROOF coyote_late_old_rule_144hz CEX as expected (m={s_old.model()[m]}: jumps {float(Fraction(str(s_old.model()[m])) + 1) / 144:.4f} s after the ledge)")
else:
    ok = False
    print("PROOF coyote_late_old_rule_144hz no counterexample: the check no longer sees the old bug")
# coyote_dropped: a press within the window must be honoured (same model)
prove("coyote_dropped_all_dt", Implies(window <= CT, allowed), DT, m >= 1)


# ---- co-simulation: the transcription (float64) against the real Movement (cosim_vertical.gd output)
def cosim(path):
    f = {k: float(v) for k, v in consts.items()}
    gg, JJ, CC = f["GRAVITY"], f["JUMP_SPEED"], f["JUMP_CUT_SPEED"]
    def apex(dt, release):
        vy, y, t, top = JJ, 0.0, 0, 0.0
        state_jump = True
        while True:
            v1 = max(vy - gg * dt, -f["MAX_FALL_SPEED"])
            if state_jump and not (t < release) and v1 > CC:
                v1 = CC
            y += v1 * dt; top = max(top, y); vy = v1; t += 1
            if vy <= 0: return top
    def coyote(dt):
        last = 0
        for k in range(1, int(0.2 / dt) + 2):
            c = f["COYOTE_TIME"]
            for _ in range(k):  # FALL entry tick and the k-1 ticks after it each subtract dt
                c = max(c - dt, 0.0)
            if c >= dt - f["COYOTE_EPS"]: last = k
        return last
    n = bad = over = 0; worst = 0.0; late = []
    for line in open(path):
        w = line.split()
        dt = float(w[1]); n += 1
        if w[0] == "APEX":
            r = int(w[2]); real = float(w[3]); pred = apex(dt, 1 << 30 if r < 0 else r)
            worst = max(worst, abs(real - pred))
            if abs(real - pred) > 1e-4: bad += 1; print(f"COSIM MISMATCH apex dt={dt} release={r} real={real} transcription={pred}")
            if real > f["JUMP_HEIGHT"] + 1e-6 or (dt >= 1e-3 and real < f["MIN_JUMP_HEIGHT"] - 1e-6): over += 1
            if r < 0 and not (f["JUMP_HEIGHT"] - JJ * dt / 2 - 1e-4 <= real <= f["JUMP_HEIGHT"] - JJ * dt / 2 + gg * dt * dt / 8 + 1e-4):
                bad += 1; print(f"COSIM full apex {real} outside the closed form at dt={dt}")
        else:
            k = int(w[2]); pred = coyote(dt)
            if k != pred: bad += 1; print(f"COSIM MISMATCH coyote dt={dt} real={k} transcription={pred}")
            if k >= 1 and (k + 1) * dt > f["COYOTE_TIME"] + f["COYOTE_EPS"]: late.append(round(1 / dt, 1))
    print(f"COSIM {n} runs, {bad} mismatches, max apex diff {worst:.2e} m (float32 velocity), {over} outside proven bounds; "
          f"real code's coyote window > COYOTE_TIME at {len(late)}/{n // 6} rates"
          f"{' incl. ' + str(sorted({h for h in late if h in (50.0, 60.0, 75.0, 90.0, 120.0, 144.0, 165.0, 240.0)})) + ' Hz' if late else ''}")
    return bad == 0 and over == 0

if len(sys.argv) > 2 and sys.argv[1] == "--cosim":
    ok = cosim(sys.argv[2]) and ok
print(f"Z3 JUMP {'PASS' if ok else 'FAIL'}")
sys.exit(0 if ok else 1)
