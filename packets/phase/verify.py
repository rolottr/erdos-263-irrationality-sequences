#!/usr/bin/env python3
"""Reconstruct the anchored finite word, replay exact tail identities and probe phase bounds."""
import sys
import hashlib
import json
from fractions import Fraction as F
import os
from contextlib import redirect_stdout
from io import StringIO

N, LENGTH = 9, 7
PRIMES = (1009, 1013)
HERE = os.path.realpath(__file__)


def local(name):
    return os.path.join(os.path.dirname(HERE), name)


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def prime(i):
    return PRIMES[i % 2]


def height(i):
    return prime(i) ** 6


def digit(seed, i, modulus):
    # Only retain the precision needed after each exact division.
    precision = modulus
    for j in range(1, i + 1):
        precision *= height(j)
    b = seed % precision
    for j in range(1, i + 1):
        precision //= height(j)
        t, rem = divmod(height(j - 1) * (b*b + 1), height(j))
        require(rem == 0, "internal division")
        b = (t - b) % precision
    return b


def construct():
    seed, period = 0, 1
    for i in range(LENGTH):
        p = prime(i + 1)
        last = i + 1 == LENGTH
        root = 0 if last else next(x for x in range(p) if (x*x + 1) % p == 0)
        level = 1
        for _ in range(3 if last else 6):
            mod = level*p
            if level > 1 and not last:
                root += level * ((-((root*root + 1)//level) * pow(2*root, -1, p)) % p)
            value = digit(seed, i, mod)
            slope = (digit(seed + period, i, mod) - value) % mod
            require(slope % level == (root-value) % level == 0, "lift precision")
            require(slope // level % p != 0, "unit derivative")
            correction = ((root-value)//level * pow(slope//level, -1, p)) % p
            seed += period*correction
            period *= p
            require(digit(seed, i, mod) == root, "root selection")
            level = mod
    center = (1 << (1 << N)) * prime(1)**2 // prime(0)**2
    seed += period*((center-seed+period//2)//period)
    return height(0)*seed - height(1), period


def replay(start, bound):
    h = height(0)
    tail = F(h, start)
    data = [start]
    worst = F(0)
    for i in range(LENGTH):
        a = 1 << (1 << (N+i))
        u, v = tail.numerator, tail.denominator
        require(u == height(i), "reduced height")
        b = (2*v + 3*u)//(2*u)
        require(0 < abs(u*b-v-u)*2 < u, "forced nonzero step")
        worst = max(worst, F(abs(b-a), a))
        require(worst < bound, "dyadic window")
        data.append(b)
        tail -= F(1, b)
        require(tail > 0, "positive remainder")
        if i:
            r = F(height(i), height(i-1))
            s = F(height(i+1), height(i))
            x, y = data[-2] - r/2, b - s/2
            require(y == x*x/r + s/2 - r/4, "center identity")
    require(tail.numerator == 1, "unit terminal tail")
    a = 1 << (1 << (N+LENGTH))
    require(abs(tail.denominator-a) * 100 < a, "terminal scale")
    data.append(tail.denominator)
    raw = "".join(format(x, "x")+"\n" for x in data).encode()
    return raw, worst


def probes():
    count = 0
    for index in (2, 3, 5, 9):
        a = 1 << (1 << index)
        for t in (F(9,10), F(1), F(11,10)):
            for r in (F(9,10), F(1), F(11,10)):
                for s in (F(9,10), F(1), F(11,10)):
                    y = t*a
                    e = s/2-r/4
                    h = r*e/(2*y)
                    require(e > 0 and h < 1/y, "positive shift")
                    require((y-h)**2/r + e - y*y/r == h*h/r, "phase residual")
                    for c in (1, 17, 1000003):
                        for sign in (-1, 1):
                            # Three times c times |(y+v)^2-y^2| < 2r, v = sign/(4ac).
                            den = 4*a*c
                            lhs = 3*c*abs(2*y.numerator*den*sign+y.denominator)*r.denominator
                            rhs = 2*r.numerator*y.denominator*den*den
                            require(lhs < rhs, "rounding margin")
                            count += 1
    return count


def self_test():
    for case, reason in (("seed", "center identity"), ("window", "dyadic window"), ("control", "CONTROL_OK")):
        buf = StringIO()
        with redirect_stdout(buf):
            try:
                run_case(case, False, False)
            except SystemExit as exc:
                code = exc.code
            else:
                code = 0
        marker = reason if case == "control" else "VIOLATION: "+reason
        require(code == (0 if case == "control" else 10) and marker in buf.getvalue(), "calibration "+case)
        print(case, code, buf.getvalue().strip())


def main():
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
    elif len(args) == 2 and args[0] == "--case" and args[1] in ("seed", "window", "control"):
        run_case(args[1], False, False)
    elif args in ([], ["--emit-input"], ["--write-constants"]):
        run_case(None, "--emit-input" in args, "--write-constants" in args)
    else:
        raise SystemExit("use --self-test, --case seed|window|control, --emit-input or --write-constants")


def run_case(case, emit_input, write_constants):
    start, period = construct()
    if emit_input:
        print(format(start, "x"))
        return
    with open(local("seed.hex")) as seed_file:
        require(seed_file.read() == format(start, "x")+"\n", "archived seed")
    if case == "seed":
        start += height(0)
    raw, worst = replay(start, F(1, 200) if case == "window" else F(1, 100))
    with open(local("replay.hex"), "rb") as ref:
        require(raw == ref.read(), "C++ transcript differs")
    count = probes()
    constants = dict(start=N, length=LENGTH, period_bits=period.bit_length(),
                     digest=hashlib.sha256(raw).hexdigest(), probes=count,
                     worst_ppb=(worst.numerator*10**9 + worst.denominator-1)//worst.denominator)
    print(json.dumps(constants, sort_keys=True))
    print("Maximum relative deviation %.12f, slack %.12f" % (float(worst), float(F(1,100)-worst)))
    if write_constants:
        with open(HERE, "rb") as source:
            digest = hashlib.sha256(source.read()).hexdigest()
        obj = dict(script=os.path.basename(HERE), script_sha256=digest, constants=constants)
        with open(local("constants.json"), "w") as out:
            print(json.dumps(obj, indent=2, sort_keys=True), file=out)
    print("CONTROL_OK" if case == "control" else "Finite replay passed")


if __name__ == "__main__":
    main()
