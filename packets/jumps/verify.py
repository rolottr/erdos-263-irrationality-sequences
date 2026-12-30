"""Finite probes of two rational-tail routes. No asymptotic inference."""
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import subprocess
import sys

BOUND = 32
FACTORS = (4, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def need(ok, what):
    if not ok:
        print("VIOLATION:", what, flush=True)
        raise SystemExit(10)


def block(factors):
    x, m = 0, 1
    for i, b in enumerate(factors):
        need(b > 1 and gcd(b, m) == 1, "non-primitive modulus")
        x += m * (-(x+i) * pow(m, -1, b) % b)
        m *= b
    return x, m


def verify_block(factors, x, m):
    for i, b in enumerate(factors):
        need(m % b == 0 and (x + i) % b == 0 and b > 1,
             f"CRT forbidden offset {i}")
        for t in (0, 1, 1000000):
            need(gcd(x + t*m + i, m) > 1, "block translation")


def verify_step(u, v, b):
    w = b*u - v
    need(w > 0, "tail positivity")
    need(Q(w, v*b) == Q(u, v) - Q(1, b), "tail identity")
    need(Q(w, u) == b - Q(v, u), "digit identity")
    need(gcd(w, v*b) % gcd(u, v) == 0, "gcd chain")
    if 2*abs(w-u) < u:
        need(b == (2*v+u)//(2*u) + 1, "digit rigidity")
    return w, v*b


def verify_bound(x, y, slack=0):
    need(x > 2 and y >= 2*x and 2*y >= x*x, "growth")
    need(Q(1, x) + Q(1, y-2) <= Q(1, x-2), "tail supersolution")
    need(Q(x-1, y-2)+slack <= Q(x, y), "jump majorant")


def verify_sylvester(x, a):
    y = x*x - x + 1
    if 1 < x <= a:
        need(y*a < x*a*a, "lower branch")
    if x > a:
        need((y-1)*a > (x-1)*a*a, "upper branch")


def self_test():
    for fault in ("shift", "tight", "zero"):
        p = subprocess.run([sys.executable, __file__, "--fault", fault],
                           text=True, capture_output=True, check=False)
        if p.returncode != 10 or "VIOLATION:" not in p.stdout:
            raise SystemExit("fault was not caught: " + fault)
        print(p.stdout.strip())
    verify_block(FACTORS, *block(FACTORS))
    verify_bound(4, 8)
    verify_step(1, 2, 3)
    print("CONTROL_OK")


def main():
    if "--fault" in sys.argv:
        fault = sys.argv[-1]
        if fault == "shift":
            x, m = block(FACTORS)
            verify_block(FACTORS, x+1, m)
        if fault == "tight":
            verify_bound(4, 8, Q(1, 100))
        if fault == "zero":
            verify_step(1, 2, 2)
        return
    if "--self-test" in sys.argv:
        self_test()
        return
    for n in range(1, len(FACTORS)+1):
        fs = FACTORS[:n]
        verify_block(fs, *block(fs))
    for u in range(1, BOUND+1):
        for v in range(u, 5*u+1):
            for d in (1, 2):
                verify_step(u, v, v//u+d)
    # Pseudo-greedy paths from reduced rationals, with a direct Fraction replay.
    lengths = {}
    for seed in range(1, BOUND+1):
        for v in range(seed, BOUND+1):
            u = seed
            if gcd(u, v) != 1:
                continue
            r = Q(u, v)
            k = 0
            while k < 10:
                if r.numerator == 1:
                    break
                x = 1/r
                b = (2*v+u)//(2*u)+1
                need(b == int(x + Q(3, 2)), "rounding")
                u1, v1 = verify_step(u, v, b)
                r = r-Q(1, b)
                need(r == Q(u1, v1), "rational replay")
                u, v = r.numerator, r.denominator
                k += 1
            key = str(k) if r.numerator == 1 else "unresolved"
            lengths[key] = lengths.get(key, 0) + 1
    for x in list(range(4, 301)) + [2**(2**j) for j in range(4, 14)]:
        for y in ((x*x+1)//2, x*x-x+1, x*x, 2*x*x):
            verify_bound(x, y)
        for a in (x-1, x, x+1):
            verify_sylvester(x, a)
    # Synthetic integral numerators with vanishing correction, including dips.
    for q in (1, 2, 17, 100000):
        top = None
        prev = None
        for n in range(120):
            def height(j):
                return (j*j + 3 + (-1)**j*j)
            def approx(j):
                return (height(j)-Q(1, 2**(j+1)))/q
            dz = height(n+1)-height(n)
            dh = approx(n+1)-approx(n)
            need(0 <= q*dh-dz < Q(1, 2), "jump quantization")
            if top is None or dz > top:
                if prev is not None:
                    need(prev + Q(1, 2*q) < dh, "record separation")
                top = dz
            prev = dh if prev is None else max(dh, prev)
    # Take the first rise from each nonterminal prefix of a pseudo-greedy orbit.
    count = 0
    for p in range(1, BOUND+1):
        for q in range(p, BOUND+1):
            u, v, ell = p, q, 1
            pending = []
            for n in range(10):
                a, c = u//gcd(u,v), v//gcd(u,v)
                if a == 1:
                    break
                pending.append((a, c, q*ell, v))
                b = (2*v+u)//(2*u)+1
                w, z = verify_step(u, v, b)
                for num, den, m, initial_v in pending:
                    need((m*num) % den == 0, "common denominator")
                    need((den*u) % initial_v == 0, "initial scaling")
                if w > u:
                    for num, den, m, initial_v in pending:
                        need(den*(w-u) >= initial_v, "positive jump")
                        need(Q(num*(w-u), u) >= 1, "first-rise lower bound")
                        need(Q(m*num*(w-u), den*u) >= 1, "lcm lower bound")
                        count += 1
                    pending = []
                u, v, ell = w, z, ell*b//gcd(ell, b)
    need(count > 0, "no tested first rise")
    # A growing-product obstruction, with actual integer denominators.
    prod = 1
    for n in range(13):
        a = 2**(2**n)
        b = a + (3*a+n)//(n+1)
        need(1+Q(3,n+1) <= Q(b,a) <= 1+Q(3,n+1)+Q(1,a), "ceiling")
        need(Q(prod,a) >= Q((n+1)*(n+2)*(n+3), 12), "cubic product")
        prod *= b
    w, z = verify_step(2, 323, 163)
    need(w == 3 and gcd(w,z) == 1, "reduced numerator increases")
    w, z = verify_step(3, 11, 5)
    need(w == 4 and z == 55 and gcd(w,z) == 1, "strict interior growth")
    prod = 1
    for n in range(13):
        b = 2**(2**n)+1
        need(b % 2 == 1 and gcd(b,prod) == 1, "no forced overlap")
        prod *= b
    # Window probes for normalized ratios 1 +/- 1/(n+1).
    for n in list(range(2, 501)) + [10**6, 10**12]:
        for c in (0, 1, 2, 6, 100, 10**6):
            a = Q(1, n+1)
            for x in (max(Q(1, 2), 1-c*a), 1, 1+a):
                for y in (max(Q(1, 2), 1-Q(c, n+2)), 1, 1+Q(1, n+2)):
                    need(x/y - 1/x <= 4*(3+c)*a, "asymmetric window")
        for s in (-1, 0, 1):
            for t in (-1, 0, 1):
                x, y = 1+Q(s, n+1), 1+Q(t, n+2)
                need((n+1)*(x/y-1/x) <= 8, "window jump bound")
    x, m = block(FACTORS)
    print(json.dumps({"crt": [x, m], "unit_depths": lengths}, sort_keys=True))
    print(f"radius=1/2={float(Q(1,2)):.6f}  boundary jump margin=0={float(Q(3,6)-Q(4,8)):.6f}")
    constants = {"seed_bound": BOUND, "block_length": len(FACTORS), "unit_depths": lengths,
                 "first_rises": count, "crt": [x, m]}
    path = Path(__file__)
    manifest = {"script": path.name, "script_sha256": sha256(path.read_bytes()).hexdigest(),
                "constants": constants}
    path.with_name("constants.json").write_text(json.dumps(manifest, indent=2, sort_keys=True)+"\n")


if __name__ == "__main__":
    main()
