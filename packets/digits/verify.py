#!/usr/bin/env python3
"""Finite checks for digit uniqueness, phase, orbit lengths and tail gaps."""

import argparse
import hashlib
import json
import math
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

CASES = ("tree", "phase", "extinct", "cantor", "control")


class Violation(Exception):
    pass


def check(ok, label):
    if not ok:
        raise Violation(label)


def nearest_digit(u, v):
    """Unique integer b with b - v/u in (1/2, 3/2]."""
    return (2 * v + 3 * u) // (2 * u)


# ---------------------------------------------------------------- KT1
def kt1_forcing(eta):
    """Exhaust reduced R = u/v at level A = 256 with v/u in [3A/4, 5A/4], u <= 24.

    Count integer digits b with |theta - 1| < eta where theta = b - v/u.
    For eta <= 1/2 there is at most one; the floor/ceil branches of the
    proposed binary tree give theta in [0,1) and [1,2): at most one of them
    is within 1/4 of 1.
    """
    A = 256
    states = 0
    dead = 0
    for u in range(1, 25):
        for v in range((3 * A * u) // 4, (5 * A * u) // 4 + 1):
            if math.gcd(u, v) != 1:
                continue
            states += 1
            x = Q(v, u)
            lo = math.floor(x + 1 - eta) - 1
            ok = [b for b in range(lo, lo + 4) if abs(b - x - 1) < eta]
            check(len(ok) <= 1, "tree mutation: two admissible digits at R=%d/%d" % (u, v))
            c = -(-v // u)                      # ceil(v/u)
            br0 = c * u - v                     # unreduced next numerator, branch delta=0
            br1 = br0 + u                       # branch delta=1
            check(0 <= br0 < u <= br1 < 2 * u, "branch ranges")
            near = [w for w in (br0, br1) if 4 * abs(w - u) <= u]
            check(len(near) <= 1, "both branches near theta=1")
            if not near:
                dead += 1
            b = nearest_digit(u, v)
            w = b * u - v
            # exact identity U_{n+1}/U_n = b R_{n+1}/R_n with R_{n+1} = R_n - 1/b
            r0 = Q(u, v)
            r1 = r0 - Q(1, b)
            check(Q(w, u) == b * r1 / r0, "ratio identity")
            check(u < 2 * w <= 3 * u, "nearest digit window")
    return states, dead


# ---------------------------------------------------------------- KT2
def kt2_phase(wrong_law):
    """Exact phase law and a non-closure witness."""
    laws = 0
    A = 2 ** 16
    for U in range(3, 60):
        for D in range(A * U + 1, A * U + 3 * U, 7):
            b = nearest_digit(U, D)
            U1 = b * U - D
            check(U1 > 0, "positive numerator")
            D1 = b * D
            pred = (b * U if wrong_law else b * b * U) % U1
            check(D1 % U1 == pred, "phase mutation: D_{n+1} != b^2 U_n mod U_{n+1}")
            laws += 1
    # witness: same (U, D mod U) and same U_{n+1}, different next phase
    U = 7
    D = A * U + 3
    D2 = D + U
    b, b2 = nearest_digit(U, D), nearest_digit(U, D2)
    U1, U1b = b * U - D, b2 * U - D2
    check(D % U == D2 % U and U1 == U1b, "witness shares state")
    p1, p2 = (b * D) % U1, (b2 * D2) % U1b
    check(p1 != p2, "phase closure would hold")
    return laws, (U, D, D2, U1, p1, p2)


# ---------------------------------------------------------------- KT3
def kt3_random_model(u_lo, u_hi, depth_claim):
    """Orbits of the nearest-digit map from X = v/u in (10, 11), gcd(u,v)=1."""
    alive = [0] * 40
    coprime_steps = 0
    steps = 0
    sylvester = 0
    starts = 0
    maxd = 0
    bits_lost = 0
    for u in range(u_lo, u_hi):
        for v in range(10 * u + 1, 11 * u):
            if math.gcd(u, v) != 1:
                continue
            starts += 1
            uu, vv = u, v
            for d in range(40):
                if uu == 1:
                    sylvester += 1
                    break
                b = nearest_digit(uu, vv)
                w = b * uu - vv
                check(uu < 2 * w <= 3 * uu, "theta window")
                if 4 * abs(w - uu) > uu:
                    break
                g = math.gcd(w, vv * b)
                check(g == math.gcd(w, b * b), "gcd identity g = gcd(w, b^2)")
                steps += 1
                if g == 1:
                    coprime_steps += 1
                un, vn = w // g, vv * b // g
                check(Q(un, vn) == Q(uu, vv) - Q(1, b), "tail replay")
                bits_lost += uu.bit_length() - un.bit_length()
                alive[d] += 1
                maxd = max(maxd, d + 1)
                uu, vv = un, vn
    check(maxd <= depth_claim, "extinct mutation: non-Sylvester survivor at depth %d > %d" % (maxd, depth_claim))
    return {"starts": starts, "alive": alive[:maxd + 1], "sylvester": sylvester,
            "max_depth": maxd, "steps": steps, "coprime_steps": coprime_steps,
            "bits_lost": bits_lost}


# ---------------------------------------------------------------- KT4
def tail_bounds(a, n, eps, extra=4):
    lo = sum(Q(1, math.ceil((1 + eps) * a(k))) for k in range(n + 1, n + 1 + extra))
    hi = sum(Q(1, math.floor((1 - eps) * a(k))) for k in range(n + 1, n + 1 + extra))
    # geometric majorant for k >= n+1+extra
    hi += Q(2, math.floor((1 - eps) * a(n + 1 + extra)))
    return lo, hi


def kt4_cantor(eps_dyadic):
    dy = lambda k: 2 ** (2 ** k)
    cu = lambda k: 2 ** (k ** 3)
    ratios = {}
    for n in range(2, 6):
        lo, hi = tail_bounds(dy, n, eps_dyadic)
        b = math.floor((1 + eps_dyadic) * dy(n))   # smallest gap in the window
        gap = Q(1, b) - Q(1, b + 1)
        rat = (hi - lo) / gap
        check(rat < 1, "cantor mutation: dyadic tail range %s >= digit gap at n=%d" % (float(rat), n))
        ratios["dyadic_n%d" % n] = rat
    for n in range(4, 7):
        eps = Q(1, 5)
        lo = sum(Q(1, math.ceil((1 + eps) * cu(k))) for k in range(n + 1, n + 3))
        b = math.ceil((1 - eps) * cu(n))            # largest gap in the window
        gap = Q(1, b) - Q(1, b + 1)
        hi_min = sum(Q(1, math.floor((1 - eps) * cu(k))) for k in range(n + 1, n + 2))
        rat = (hi_min - lo) / gap
        check(rat > 1, "cubic tail range should exceed digit gap at n=%d" % n)
        ratios["cubic_n%d" % n] = rat
    return ratios


def verify(case):
    states, dead = kt1_forcing(Q(3, 5) if case == "tree" else Q(1, 2))
    laws, wit = kt2_phase(case == "phase")
    small = kt3_random_model(2, 160, 4 if case == "extinct" else 8)
    big = kt3_random_model(2000, 2006, 12)
    rats = kt4_cantor(Q(1, 3) if case == "cantor" else Q(1, 5))
    dy_max = max(v for k, v in rats.items() if k.startswith("dyadic"))
    cu_min = min(v for k, v in rats.items() if k.startswith("cubic"))
    return {
        "kt1_states": states, "kt1_dead_states": dead,
        "kt2_laws": laws, "kt2_witness": "U=%d D=%d D'=%d U1=%d phases %d vs %d" % wit,
        "kt3_small_starts": small["starts"], "kt3_small_maxdepth": small["max_depth"],
        "kt3_small_alive": " ".join(map(str, small["alive"])),
        "kt3_small_sylvester": small["sylvester"],
        "kt3_big_starts": big["starts"], "kt3_big_maxdepth": big["max_depth"],
        "kt3_big_alive": " ".join(map(str, big["alive"])),
        "kt3_big_sylvester": big["sylvester"],
        "kt3_coprime_permille": (1000 * (small["coprime_steps"] + big["coprime_steps"])) // (small["steps"] + big["steps"]),
        "kt3_bits_lost_per_step_milli": (1000 * (small["bits_lost"] + big["bits_lost"])) // (small["steps"] + big["steps"]),
        "kt4_dyadic_max_ratio_milli": int(1000 * dy_max),
        "kt4_cubic_min_ratio": int(cu_min),
    }


def self_test():
    for name in CASES:
        r = subprocess.run([sys.executable, __file__, "--case", name], text=True, capture_output=True)
        control = name == "control"
        lines = r.stdout.splitlines()
        ok = (r.returncode == 0 and "CONTROL_OK" in lines) if control else (
            r.returncode == 10 and any(l.startswith("VIOLATION: " + name + " mutation") for l in lines))
        if not ok:
            print("self-test failure for %s: rc=%d %s %s" % (name, r.returncode, r.stdout, r.stderr))
            raise SystemExit(1)
        print("CONTROL_OK" if control else "VIOLATION: %s mutation detected (planted)" % name)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--write-constants", action="store_true")
    ap.add_argument("--case", choices=CASES)
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    try:
        c = verify(args.case)
    except Violation as exc:
        print("VIOLATION: %s" % exc)
        raise SystemExit(10)
    if args.write_constants:
        manifest = {"script": Path(__file__).name,
                    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    "constants": c}
        Path(__file__).with_name("constants.json").write_text(
            json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(c, sort_keys=True))
    print("KT3 coprime-step fraction = %.3f, mean numerator bits lost per surviving step = %.3f"
          % (c["kt3_coprime_permille"] / 1000, c["kt3_bits_lost_per_step_milli"] / 1000))
    print("KT4 dyadic max tail/gap = %.4f (<1, sampled gap preserved); cubic min tail/gap = %d (>1, sampled gap exceeded)"
          % (c["kt4_dyadic_max_ratio_milli"] / 1000, c["kt4_cubic_min_ratio"]))
    print("CONTROL_OK" if args.case == "control" else "Finite digit checks passed")


if __name__ == "__main__":
    main()
