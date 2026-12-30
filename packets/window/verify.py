#!/usr/bin/env python3
"""Finite arithmetic checks for the one-sided #263(i) reduction, Python 3.9."""

import argparse
import hashlib
import json
import math
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

BAND = Q(1, 5)
INNER = Q(1, 3)
LOSS = Q(1, 16)
SMALL = Q(1, 256)
NOISE = Q(1, 100)


class Violation(Exception):
    pass


def check(ok, label):
    if not ok:
        raise Violation(label)


def distance(x):
    return min(x % 1, (-x) % 1)


def tail_step(u, d, b):
    w = b * u - d
    check(w > 0, "positive remainder")
    g = math.gcd(w, d * b)
    direct = Q(u, d) - Q(1, b)
    check((w // g, d * b // g) == (direct.numerator, direct.denominator),
          "fraction replay")
    check(math.gcd(u, d) == math.gcd(u, w), "adjacent gcd")
    check(g % math.gcd(u, d) == 0, "persistent gcd")
    return w, d * b, g


def forcing(m, a, sign, use_floor=False):
    d = (a - 1) * m - sign
    b = d // m + 1 if use_floor else (2 * d + 3 * m) // (2 * m)
    check(b == a, "floor mutation")
    w, den, g = tail_step(m, d, b)
    check(w == m + sign and g == math.gcd(w, b * b), "one-step cancellation")
    check(abs(Q(w * a * a, den) - 1) <= Q(2, m) + Q(4, a), "tail window")
    return g


def test_tails():
    count = 0
    for i in (3, 4, 6, 8, 10, 12):
        a = 1 << (1 << i)
        for k in (2, 3, 5, 8):
            m = 1 << k
            check(forcing(m, a, 1) == 1, "growing reduced numerator")
            check(forcing(m - 1, a, 1) == m, "complete cancellation")
            check(forcing(m, a, -1) == 1, "shrinking reduced numerator")
            count += 3
    for bs in ((4, 16, 256, 65536), (5, 17, 253, 65537), (6, 18, 252, 65520)):
        r = sum((Q(1, b) for b in bs), Q(1, 1 << 32))
        u, d = r.numerator, r.denominator
        p = l = 1
        for n, b in enumerate(bs, 1):
            a = 1 << (1 << n)
            v, c = Q(d, a), Q(b, a)
            jump = v * (c - 1)
            check(0 < u - v / c <= 4 * v / a, "tail error")
            check(u - v + jump == jump ** 2 / (v + jump) + u - v / c,
                  "linearization")
            w, den, g = tail_step(u, d, b)
            check(Q(den, a * a) == v + jump, "normalized recurrence")
            p *= b
            l = math.lcm(l, b)
            check(g % (p // l) == 0, "product/lcm")
            if jump > 0:
                t = v + jump * Q(99, 100)
                check(t - 2 * jump < u <= t + 4 * v / a, "upward crossing")
            u, d = w, den
            count += 1
    return count


def forbidden(primes, start, corrupt=False):
    y, period = 0, 1
    for i, p in enumerate(primes):
        y += period * ((-i - y) * pow(period, -1, p) % p)
        period *= p
    y += ((start - y + period - 1) // period) * period
    y += int(corrupt)
    check(start <= y < start + period, "CRT location")
    for i, p in enumerate(primes):
        check((y + i) % p == 0, "CRT mutation")
    return y, period


def test_gaps():
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    count = 0
    for h in (2, 5, len(primes)):
        for start in (102, 1000, 10**6, 10**24):
            y, period = forbidden(primes[:h], start)
            for i in range(h):
                check(math.gcd(y + i, period) > 1, "forbidden block")
            for s in (1, 2, 3, 16):
                top = y + h - 1 + (s - 1) * period
                t = Q(top) + Q(1, 2)
                for u in (y - 1, y - 2, y - 101):
                    v = (u + t) / 2
                    jump = v * v / u - v
                    check(v <= t < v + jump, "threshold crossing")
                    check(t - 2 * jump < u <= t + NOISE, "threshold sandwich")
                    check(2 * jump >= s * h, "multi-threshold charge")
                    count += 1
    return count


def pair_loss(b, b_next, d, d_next, err, err_next, loss=LOSS):
    check(max(abs(err), abs(err_next), abs(b_next - b)) <= NOISE, "pair noise")
    check((2 * d - d_next + err_next - err).denominator == 1, "integer increment")
    if distance(b) >= BAND:
        check(abs(d - b) + abs(d_next - b_next) >= loss, "loss mutation")


def test_pairs():
    count = 0
    for n in (100, 10000, 10**8, 10**16):
        for i in (0, 3, 4, 5, 10, 16, 19):
            b = 8 + Q(i, 20)
            for shift in (-NOISE, Q(0), NOISE):
                for j in (-2, 0, 2):
                    d = b + Q(j, 16)
                    dn = 2 * d + 2 * shift - round(b)
                    pair_loss(b, b + shift, d, dn, -shift, shift)
                    x, y = d - b, dn - b - shift
                    if distance(b) >= BAND:
                        gain = x / (n + 1) + y / (n + 2)
                        excess = max(0, x - SMALL) + max(0, y - SMALL)
                        check(gain <= 2 * excess / (n + 1), "paired gain")
                    count += 1
    return count


def mass(x):
    k = math.floor(x)
    return k * (1 - 2 * INNER) + max(0, min(1 - 2 * INNER, x - k - INNER))


def test_bands():
    count = 0
    for base in (1, 10, 10**6):
        for j in (0, 11, 12, 19, 20, 40, 48, 59):
            x = base + Q(j, 60)
            for gain in (Q(-1, 4), Q(0), SMALL, Q(1, 8), Q(2, 15), Q(1, 3), Q(7, 2)):
                change = mass(x + gain) - mass(x)
                check(change <= max(0, gain), "band upper bound")
                if distance(x) < BAND:
                    check(change <= 2 * max(0, gain - Q(1, 16)), "band entry cost")
                count += 1
    return count


def test_normalization():
    count = 0
    for n in (10, 10**3, 10**9, 10**30):
        for a in (Q(1, 2), Q(1, 10), Q(1, 1000)):
            for f in (Q(1, 2), Q(21, 2), Q(10**4)):
                v, l = n * f, Q(7, 3)
                ln = l * (1 + a / (n + 1))
                for e in (Q(0), Q(1, n), Q(1, 100)):
                    c = 1 + (1 + a) / n + e - Q(1, 3 * n)
                    d, b = v * (c - 1), (1 + a) * f
                    fn = v * c / (n + 1)
                    check(fn / ln - f / l == (d - b) / ((n + 1) * ln),
                          "normalized loss identity")
                    check(fn <= f * (1 + a / (n + 1) + e), "upper growth")
                    count += 1
    return count


def verify(mutation):
    forcing(8, 256, 1, mutation == "floor")
    forbidden((3, 5, 7), 100, mutation == "CRT")
    pair_loss(Q(41, 5), Q(41, 5), Q(81, 10), Q(41, 5), Q(0), Q(0),
              Q(1, 8) if mutation == "loss" else LOSS)
    margin = BAND - 2 * LOSS - 3 * NOISE
    check(margin > 0 and 4 * SMALL < LOSS / 2, "strict margins")
    return {"tail_checks": test_tails(), "gap_checks": test_gaps(),
            "pair_checks": test_pairs(), "band_checks": test_bands(),
            "normalization_checks": test_normalization(), "margin": str(margin)}


def self_test():
    for name in ("floor", "CRT", "loss", "control"):
        result = subprocess.run([sys.executable, __file__, "--case", name],
                                text=True, capture_output=True)
        control = name == "control"
        expected = "CONTROL_OK" if control else "VIOLATION: " + name + " mutation"
        if result.returncode != (0 if control else 10) or expected not in result.stdout.splitlines():
            raise SystemExit("Unexpected self-test result for " + name + ": " +
                             result.stdout + result.stderr)
        print(expected)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--write-constants", action="store_true")
    parser.add_argument("--case", choices=("floor", "CRT", "loss", "control"))
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    try:
        constants = verify(args.case)
    except Violation as exc:
        print("VIOLATION:", exc)
        raise SystemExit(10)
    if args.write_constants:
        manifest = {"script": Path(__file__).name,
                    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    "constants": constants}
        Path(__file__).with_name("constants.json").write_text(
            json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(constants, sort_keys=True))
    print("Pair margin %s = %.6f" % (constants["margin"], float(Q(constants["margin"]))))
    print("CONTROL_OK" if args.case == "control" else "Finite arithmetic checks passed")


if __name__ == "__main__":
    main()
