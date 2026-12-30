#!/usr/bin/env python3
"""Finite pseudo-greedy orbit, ramp, difference and convergent checks for Erdős #263(i)."""

from fractions import Fraction
import hashlib
import json
import math
from math import gcd
import os
import subprocess
import sys

EXIT_OK = 0
EXIT_FAIL = 1
EXIT_USAGE = 2
EXIT_VIOLATION = 10

CROSSCHECK_Q_MAX = 40
CROSSCHECK_STEPS = 9
SCAN_Q_MAX = 250
SCAN_MAX_STEPS = 80
REGIME_N_MAX = 100
CONVERGENT_TERMS = 11


class Violation(Exception):
    def __init__(self, check_name, message, details=None):
        super().__init__(message)
        self.record = {
            "check": check_name,
            "message": message,
            "details": details or {},
        }


def centered_mod(val, mod):
    rem = val % mod
    if 2 * rem >= mod:
        rem -= mod
    return rem


def pseudo_greedy_exact_bigint(p, q, steps):
    g0 = gcd(p, q)
    u, v = p // g0, q // g0
    out = []
    for _ in range(steps):
        if u == 1:
            break
        e = centered_mod(v, u)
        b = (v - e) // u + 1
        w = u - e
        v_raw = v * b
        gn = gcd(w, v_raw)
        u_next = w // gn
        v_next = v_raw // gn
        out.append((u, e, b, gn, u_next))
        u, v = u_next, v_next
    return out


def pseudo_greedy_modular(p, q, max_steps=120):
    g0 = gcd(p, q)
    u0, v0 = p // g0, q // g0
    if u0 == 1:
        return {
            "hit1": True,
            "tau": 0,
            "u_seq": [1],
            "e_seq": [],
            "g_seq": [],
            "max_u": 1,
        }
    u_list = [u0]
    e_list = []
    g_list = []

    def eval_v_mod(n_target, mod_target):
        mods = [0] * (n_target + 1)
        mods[n_target] = mod_target
        for k in range(n_target - 1, -1, -1):
            mods[k] = u_list[k] * g_list[k] * mods[k + 1]
        vk = v0 % mods[0]
        for k in range(n_target):
            uk = u_list[k]
            ek = e_list[k]
            gk = g_list[k]
            mk_next = mods[k + 1]
            bk_mod = ((vk - ek) // uk + 1) % (gk * mk_next)
            prod = (vk * bk_mod) % (gk * mk_next)
            vk = (prod // gk) % mk_next
        return vk

    for n in range(max_steps):
        un = u_list[n]
        vn_mod_u = eval_v_mod(n, un)
        en = centered_mod(vn_mod_u, un)
        wn = un - en
        vn_mod_uw = eval_v_mod(n, un * wn)
        bn_mod_w = ((vn_mod_uw - en) // un + 1) % wn
        vb_mod_w = (vn_mod_uw * bn_mod_w) % wn
        gn = gcd(wn, vb_mod_w)
        un_next = wn // gn
        e_list.append(en)
        g_list.append(gn)
        u_list.append(un_next)
        if un_next == 1:
            return {
                "hit1": True,
                "tau": n + 1,
                "u_seq": u_list,
                "e_seq": e_list,
                "g_seq": g_list,
                "max_u": max(u_list),
            }
    return {
        "hit1": False,
        "tau": -1,
        "u_seq": u_list,
        "e_seq": e_list,
        "g_seq": g_list,
        "max_u": max(u_list),
    }


def check_c1_modular_crosscheck(q_max=CROSSCHECK_Q_MAX, steps=CROSSCHECK_STEPS):
    checked = 0
    for q in range(3, q_max + 1):
        for p in range(2, q):
            if gcd(p, q) != 1:
                continue
            ref = pseudo_greedy_exact_bigint(p, q, steps)
            mod = pseudo_greedy_modular(p, q, max_steps=steps)
            if len(mod["e_seq"]) != len(ref):
                raise Violation(
                    "C1_modular_crosscheck",
                    f"step count mismatch at {p}/{q}",
                    {"p": p, "q": q, "ref_len": len(ref), "mod_len": len(mod["e_seq"])},
                )
            for idx, (u, e, _b, gn, u_next) in enumerate(ref):
                if (
                    mod["u_seq"][idx] != u
                    or mod["e_seq"][idx] != e
                    or mod["g_seq"][idx] != gn
                    or mod["u_seq"][idx + 1] != u_next
                ):
                    raise Violation(
                        "C1_modular_crosscheck",
                        f"trajectory mismatch at {p}/{q} step {idx}",
                        {"p": p, "q": q, "step": idx},
                    )
            checked += 1
    return {"pairs_checked": checked, "q_max": q_max, "steps": steps}


def check_c2_pseudo_greedy_scan(q_max=SCAN_Q_MAX, max_steps=SCAN_MAX_STEPS):
    total = 0
    avoided = 0
    kill_by_g = 0
    max_tau = -1
    max_tau_pair = None
    max_u = -1
    max_u_pair = None
    for q in range(3, q_max + 1):
        for p in range(2, q):
            if gcd(p, q) != 1:
                continue
            total += 1
            res = pseudo_greedy_modular(p, q, max_steps=max_steps)
            if not res["hit1"]:
                avoided += 1
                continue
            # Algebraic invariant: w_n = u_n - e_n >= 2 whenever u_n >= 2, so hitting 1 requires g_n >= 2.
            final_u = res["u_seq"][-2]
            final_e = res["e_seq"][-1]
            final_w = final_u - final_e
            final_g = res["g_seq"][-1]
            if final_w < 2 or final_g != final_w:
                raise Violation(
                    "C2_pseudo_greedy_scan",
                    f"final collapse invariant broken at {p}/{q}",
                    {"p": p, "q": q, "final_w": final_w, "final_g": final_g},
                )
            kill_by_g += 1
            if res["tau"] > max_tau:
                max_tau = res["tau"]
                max_tau_pair = (p, q)
            if res["max_u"] > max_u:
                max_u = res["max_u"]
                max_u_pair = (p, q)
    if avoided != 0:
        raise Violation(
            "C2_pseudo_greedy_scan",
            f"unexpected orbits still running at the step limit in q <= {q_max}",
            {"avoided": avoided, "q_max": q_max},
        )
    # Exact replay of six selected witnesses
    witness_specs = [
        (185, 358, 19, 197),
        (2, 323, 15, 16),
        (2, 1223, 22, 21),
        (913, 1477, 12, 7439),
        (1514, 2479, 10, 9553),
        (178, 2089, 11, 2209),
    ]
    witness_out = {}
    for wp, wq, exp_tau, exp_max_u in witness_specs:
        r = pseudo_greedy_modular(wp, wq, max_steps=60)
        if not r["hit1"] or r["tau"] != exp_tau or r["max_u"] != exp_max_u:
            raise Violation(
                "C2_witness_replay",
                f"witness {wp}/{wq} mismatch",
                {
                    "p": wp,
                    "q": wq,
                    "expected_tau": exp_tau,
                    "actual_tau": r["tau"],
                    "expected_max_u": exp_max_u,
                    "actual_max_u": r["max_u"],
                },
            )
        witness_out[f"{wp}/{wq}"] = {
            "tau": r["tau"],
            "max_u": r["max_u"],
            "ratio_exact": f"{r['max_u']}/{wp}",
            "ratio_float": float(Fraction(r["max_u"], wp)),
        }
    return {
        "q_max": q_max,
        "total_rationals": total,
        "avoided": avoided,
        "kill_by_g": kill_by_g,
        "max_tau": max_tau,
        "max_tau_pair": f"{max_tau_pair[0]}/{max_tau_pair[1]}",
        "max_u": max_u,
        "max_u_pair": f"{max_u_pair[0]}/{max_u_pair[1]}",
        "witnesses": witness_out,
    }


def check_c3_plus_d_ramps(ramp_specs=None):
    if ramp_specs is None:
        ramp_specs = [
            (1, 3, 15, 16),
            (2, 5, 12, 15),
            (3, 7, 10, 14),
            (5, 11, 8, 13),
        ]
    verified = []
    for d, k, m, exp_tau in ramp_specs:
        prod_mod = 1
        for j in range(1, m + 1):
            prod_mod *= k + j * d
        v0 = k * prod_mod - d
        if gcd(k, v0) != 1:
            raise Violation(
                "C3_plus_d_ramps",
                f"non-coprime ramp seed for d={d}, k={k}",
                {"d": d, "k": k, "gcd": gcd(k, v0)},
            )
        res = pseudo_greedy_modular(k, v0, max_steps=60)
        expected_u = [k + j * d for j in range(m + 1)]
        if res["u_seq"][: m + 1] != expected_u:
            raise Violation(
                "C3_plus_d_ramps",
                f"+{d} ramp u-prefix mismatch",
                {
                    "d": d,
                    "k": k,
                    "m": m,
                    "expected": expected_u,
                    "actual": res["u_seq"][: m + 1],
                },
            )
        if any(g != 1 for g in res["g_seq"][:m]):
            raise Violation(
                "C3_plus_d_ramps",
                f"+{d} ramp had premature gcd > 1",
                {"d": d, "g_prefix": res["g_seq"][:m]},
            )
        if not res["hit1"] or res["tau"] != exp_tau:
            raise Violation(
                "C3_plus_d_ramps",
                f"+{d} ramp stopping time mismatch",
                {"d": d, "expected_tau": exp_tau, "actual_tau": res["tau"]},
            )
        # Also verify pairwise coprimality of b_0..b_{min(m,4)-1} directly in big-int
        small_ref = pseudo_greedy_exact_bigint(k, v0, min(m, 4))
        bs = [row[2] for row in small_ref]
        for i in range(len(bs)):
            for j in range(i + 1, len(bs)):
                if gcd(bs[i], bs[j]) != 1:
                    raise Violation(
                        "C3_plus_d_ramps",
                        f"non-coprime b_{i}, b_{j} on +{d} ramp",
                        {"d": d, "i": i, "j": j},
                    )
        verified.append(
            {
                "d": d,
                "k": k,
                "m": m,
                "v0_bits": v0.bit_length(),
                "tau": res["tau"],
                "final_g": res["g_seq"][-1],
            }
        )
    return {"ramps": verified}


def compute_exact_H_series(delta_fn, n_max):
    prod = Fraction(1, 1)
    hs = []
    for n in range(n_max):
        dn = delta_fn(n)
        hs.append(Fraction(1, 2) * prod / (1 + dn))
        prod *= 1 + dn
    d1 = [hs[i + 1] - hs[i] for i in range(n_max - 1)]
    d2 = [hs[i + 2] - 2 * hs[i + 1] + hs[i] for i in range(n_max - 2)]
    return hs, d1, d2


def check_c4_bounded_jumps_and_k2(
    n_max=REGIME_N_MAX,
    harmonic_upper_bound=Fraction(1, 2),
    osc_upper_bound=Fraction(1, 1),
    two_sided_upper_bound=Fraction(3, 2),
    crt_a_override=None,
):
    # 1. Monotone delta_n = 1/(n+1): H_n = (n+1)^2 / (2(n+2))? Wait: compute exactly via Fraction!
    # prod_{j<n}(1+1/(j+1)) = n+1, so H_n = (1/2)*(n+1)/(1 + 1/(n+1)) = (n+1)^2 / (2(n+2))
    # d1_n = H_{n+1} - H_n < 1/2 for all n >= 0 and approaches 1/2 from below!
    _, d1_harm, _ = compute_exact_H_series(lambda n: Fraction(1, n + 1), n_max)
    max_d1_harm = max(d1_harm)
    if max_d1_harm > harmonic_upper_bound:
        raise Violation(
            "C4_k1_harmonic",
            "Delta H_n exceeded upper bound for delta_n = 1/(n+1)",
            {
                "max_d1_exact": str(max_d1_harm),
                "max_d1_float": float(max_d1_harm),
                "bound_exact": str(harmonic_upper_bound),
            },
        )

    # 2. Adversarial periodic drops delta_n in [0, 1/(n+1)]: drop to 0 every 20 steps -> d1 < 1
    _, d1_drop, _ = compute_exact_H_series(
        lambda n: Fraction(0, 1) if n % 20 == 19 else Fraction(1, n + 1), n_max
    )
    max_d1_drop = max(d1_drop)
    if max_d1_drop >= osc_upper_bound:
        raise Violation(
            "C4_k1_osc_drop",
            "Delta H_n reached or exceeded upper bound for periodic-drop [0, 1/(n+1)]",
            {
                "max_d1_exact": str(max_d1_drop),
                "max_d1_float": float(max_d1_drop),
                "bound_exact": str(osc_upper_bound),
            },
        )

    # 3. Two-sided alternating [-2/(n+1), 1/(n+1)] (n>=2): d1 < 3/2
    _, d1_two, _ = compute_exact_H_series(
        lambda n: Fraction(1, n + 1)
        if n % 2 == 0
        else (Fraction(-2, n + 2) if n >= 2 else Fraction(0, 1)),
        n_max,
    )
    max_d1_two = max(d1_two)
    if max_d1_two >= two_sided_upper_bound:
        raise Violation(
            "C4_k1_two_sided",
            "Delta H_n exceeded bound for two-sided [-2/(n+1), 1/(n+1)]",
            {
                "max_d1_exact": str(max_d1_two),
                "max_d1_float": float(max_d1_two),
                "bound_exact": str(two_sided_upper_bound),
            },
        )

    # 4. k=2 lift regime: delta_n = 3/(2(n+1)) -> d1 grows while d2 strictly decreases toward 0
    _, d1_c15, d2_c15 = compute_exact_H_series(lambda n: Fraction(3, 2 * (n + 1)), n_max)
    if not (d1_c15[-1] > d1_c15[10] and d2_c15[-1] < d2_c15[10] and d2_c15[-1] < Fraction(1, 20)):
        raise Violation(
            "C4_k2_c15",
            "delta_n = 3/(2(n+1)) failed k=2 divergence/decay signature",
            {"d1_last": float(d1_c15[-1]), "d2_last": float(d2_c15[-1])},
        )

    # 5. Sharp boundary control: delta_n = 2/(n+1) has H_n = (n^2 + n + 2)/4 - 1/(n+3),
    # so Delta^2 H_n == 1/2 - 2/((n+3)(n+4)(n+5)) identically (converging to 1/2 > 0)!
    _, _, d2_c20 = compute_exact_H_series(lambda n: Fraction(2, n + 1), n_max)
    for idx, val in enumerate(d2_c20):
        expected_val = Fraction(1, 2) - Fraction(2, (idx + 3) * (idx + 4) * (idx + 5))
        if val != expected_val:
            raise Violation(
                "C4_k2_boundary_c2",
                f"delta_n = 2/(n+1) failed exact Delta^2 H_n formula at n={idx}",
                {"n": idx, "val": str(val), "expected": str(expected_val)},
            )

    # 6. Quadratic CRT barrier witness: u_n = a + n(n-1) avoids all primes in {2,3,5,7,11,13} (M=30030)
    odd_primes = [3, 5, 7, 11, 13]
    modulus = 2
    for p in odd_primes:
        modulus *= p
    if crt_a_override is not None:
        a_val = crt_a_override
    else:
        # Choose a_val odd such that 1 - 4*a_val is a quadratic non-residue mod each p in odd_primes
        rem_a = 1
        cur_mod = 2
        for p in odd_primes:
            qrs = {(x * x) % p for x in range(p)}
            chosen = None
            for cand in range(p):
                if (1 - 4 * cand) % p not in qrs:
                    chosen = cand
                    break
            if chosen is None:
                raise Violation("C4_quadratic_crt", f"no QNR found mod {p}", {"p": p})
            # Lift rem_a mod cur_mod and chosen mod p
            inv_m = pow(cur_mod, -1, p)
            t = ((chosen - rem_a) * inv_m) % p
            rem_a = rem_a + cur_mod * t
            cur_mod *= p
        a_val = rem_a

    # Exhaustively check every residue n in 0..modulus-1 (exact full period!)
    for n in range(modulus):
        un = a_val + n * (n - 1)
        if gcd(un, modulus) != 1:
            raise Violation(
                "C4_quadratic_crt",
                f"u_n = {a_val} + n(n-1) failed coprimality to {modulus} at n={n}",
                {"a": a_val, "n": n, "modulus": modulus, "gcd": gcd(un, modulus)},
            )
    # Check Delta^2 u_n == 2 directly on sample indices
    for n in range(5):
        u0 = a_val + n * (n - 1)
        u1 = a_val + (n + 1) * n
        u2 = a_val + (n + 2) * (n + 1)
        if (u2 - 2 * u1 + u0) != 2:
            raise Violation("C4_quadratic_crt", "second difference != 2", {"n": n})

    return {
        "n_max": n_max,
        "max_d1_harm_exact": str(max_d1_harm),
        "max_d1_harm_float": float(max_d1_harm),
        "max_d1_drop_exact": str(max_d1_drop),
        "max_d1_drop_float": float(max_d1_drop),
        "max_d1_two_exact": str(max_d1_two),
        "max_d1_two_float": float(max_d1_two),
        "d2_c15_last_float": float(d2_c15[-1]),
        "d2_c20_last_exact": str(d2_c20[-1]),
        "d2_c20_last_float": float(d2_c20[-1]),
        "crt_modulus": modulus,
        "crt_a": a_val,
    }


def check_c5_convergents(num_terms=CONVERGENT_TERMS):
    # Exact rational sum S = sum_{k=0}^{num_terms-1} 1 / 2^{2^k}
    s_exact = Fraction(0, 1)
    for k in range(num_terms):
        s_exact += Fraction(1, 1 << (1 << k))
    # Compute continued fraction convergents up to q <= 10^4
    a, b = s_exact.numerator, s_exact.denominator
    p0, q0, p1, q1 = 0, 1, 1, 0
    convs = []
    while b != 0:
        c = a // b
        p2, q2 = c * p1 + p0, c * q1 + q0
        if q2 > 10000:
            break
        if p2 > 0 and q2 > 0:
            convs.append((p2, q2))
        p0, q0, p1, q1 = p1, q1, p2, q2
        a, b = b, a % b
    if len(convs) < 6:
        raise Violation(
            "C5_convergents",
            "too few convergents produced",
            {"count": len(convs)},
        )
    # Run exact pseudo-greedy on every positive convergent
    conv_taus = {}
    for cp, cq in convs:
        r = pseudo_greedy_modular(cp, cq, max_steps=60)
        if not r["hit1"]:
            raise Violation(
                "C5_convergents",
                f"convergent {cp}/{cq} did not hit u=1",
                {"p": cp, "q": cq},
            )
        conv_taus[f"{cp}/{cq}"] = r["tau"]
    # Verify exact Sylvester squaring drift on 40/49:
    # Use floor(v/u)+1 for this separate drift test, check for a unit numerator and b_6 / 2^{64} drifts > 0.1
    u, v = 40, 49
    hit1_step = -1
    b_errs = []
    for n in range(7):
        target = 1 << (1 << n)
        b = (v // u) + 1
        err = Fraction(abs(b - target), target)
        b_errs.append(err)
        w = u * b - v
        vn = v * b
        g = gcd(w, vn)
        u, v = w // g, vn // g
        if u == 1 and hit1_step == -1:
            hit1_step = n
    if hit1_step < 0 or b_errs[-1] <= Fraction(1, 10):
        raise Violation(
            "C5_convergents",
            "40/49 failed expected Sylvester collapse + squaring drift",
            {"hit1_step": hit1_step, "err_n6_float": float(b_errs[-1])},
        )
    return {
        "convergent_count": len(convs),
        "convergent_taus": conv_taus,
        "w40_49_hit1_step": hit1_step,
        "w40_49_err_n6_float": float(b_errs[-1]),
    }


def run_all_checks(
    harmonic_upper_bound=Fraction(1, 2),
    ramp_specs=None,
    crt_a_override=None,
):
    c1 = check_c1_modular_crosscheck()
    c2 = check_c2_pseudo_greedy_scan()
    c3 = check_c3_plus_d_ramps(ramp_specs=ramp_specs)
    c4 = check_c4_bounded_jumps_and_k2(
        harmonic_upper_bound=harmonic_upper_bound,
        crt_a_override=crt_a_override,
    )
    c5 = check_c5_convergents()
    return {"C1": c1, "C2": c2, "C3": c3, "C4": c4, "C5": c5}


def emit_constants(res, path):
    with open(os.path.abspath(__file__), "rb") as fh:
        digest = hashlib.sha256(fh.read()).hexdigest()
    const = {
        "script_sha256": digest,
        "C1_Q_MAX": res["C1"]["q_max"],
        "C1_PAIRS_CHECKED": res["C1"]["pairs_checked"],
        "C2_LOCAL_Q_MAX": res["C2"]["q_max"],
        "C2_LOCAL_TOTAL": res["C2"]["total_rationals"],
        "C2_LOCAL_AVOIDED": res["C2"]["avoided"],
        "C2_LOCAL_MAX_TAU": res["C2"]["max_tau"],
        "C2_LOCAL_MAX_TAU_PAIR": res["C2"]["max_tau_pair"],
        "C2_LOCAL_MAX_U": res["C2"]["max_u"],
        "C2_WITNESS_185_358_TAU": res["C2"]["witnesses"]["185/358"]["tau"],
        "C2_WITNESS_2_1223_TAU": res["C2"]["witnesses"]["2/1223"]["tau"],
        "C2_WITNESS_1514_2479_MAX_U": res["C2"]["witnesses"]["1514/2479"]["max_u"],
        "C2_WITNESS_178_2089_RATIO_6DP": f"{res['C2']['witnesses']['178/2089']['ratio_float']:.6f}",
        "C3_RAMP_D1_TAU": res["C3"]["ramps"][0]["tau"],
        "C3_RAMP_D2_TAU": res["C3"]["ramps"][1]["tau"],
        "C3_RAMP_D3_TAU": res["C3"]["ramps"][2]["tau"],
        "C3_RAMP_D5_TAU": res["C3"]["ramps"][3]["tau"],
        "C4_MAX_D1_HARM_6DP": f"{res['C4']['max_d1_harm_float']:.6f}",
        "C4_MAX_D1_DROP_6DP": f"{res['C4']['max_d1_drop_float']:.6f}",
        "C4_MAX_D1_TWO_6DP": f"{res['C4']['max_d1_two_float']:.6f}",
        "C4_D2_C15_LAST_6DP": f"{res['C4']['d2_c15_last_float']:.6f}",
        "C4_D2_C20_LAST_6DP": f"{res['C4']['d2_c20_last_float']:.6f}",
        "C4_CRT_MODULUS": res["C4"]["crt_modulus"],
        "C4_CRT_A": res["C4"]["crt_a"],
        "C5_CONVERGENT_COUNT": res["C5"]["convergent_count"],
        "C5_40_49_HIT1_STEP": res["C5"]["w40_49_hit1_step"],
        "C5_40_49_ERR_N6_6DP": f"{res['C5']['w40_49_err_n6_float']:.6f}",
    }
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(const, fh, indent=2, sort_keys=True)
        fh.write("\n")


def print_report(res):
    out = sys.stdout
    c1, c2, c3, c4, c5 = res["C1"], res["C2"], res["C3"], res["C4"], res["C5"]
    out.write("Erdos #263 Part (i) Compute Verifier (exact integer/Fraction arithmetic)\n")
    out.write(
        f"C1: modular reduced-u engine == direct big-int on all {c1['pairs_checked']} coprime pairs "
        f"2<=p<q<={c1['q_max']} (steps<={c1['steps']})  OK\n"
    )
    out.write(
        f"C2: exhaustive pseudo-greedy q<={c2['q_max']}: total={c2['total_rationals']}, "
        f"avoided={c2['avoided']}, kill_by_g={c2['kill_by_g']} (100.0%), "
        f"max_tau={c2['max_tau']} ({c2['max_tau_pair']}), max_u={c2['max_u']} ({c2['max_u_pair']})  OK\n"
    )
    w = c2["witnesses"]
    out.write(
        f"C2b: witness replays: 185/358 tau={w['185/358']['tau']}, "
        f"2/1223 tau={w['2/1223']['tau']}, 1514/2479 max_u={w['1514/2479']['max_u']}, "
        f"178/2089 max_u/u0={w['178/2089']['ratio_exact']}={w['178/2089']['ratio_float']:.6f}  OK\n"
    )
    ramp_str = ", ".join(
        f"(d={r['d']},k={r['k']},m={r['m']},tau={r['tau']},g_end={r['final_g']})"
        for r in c3["ramps"]
    )
    out.write(f"C3: constructive +d-ramps verified: {ramp_str}  OK\n")
    out.write(
        f"C4: k=1 & k=2 exact Fraction checks (n<{c4['n_max']}): "
        f"max_dH[1/(n+1)]={c4['max_d1_harm_float']:.6f} (<= 1/2), "
        f"max_dH[drop]={c4['max_d1_drop_float']:.6f} (< 1), "
        f"max_dH[two-sided]={c4['max_d1_two_float']:.6f} (< 3/2), "
        f"d2H[1.5/(n+1)]_last={c4['d2_c15_last_float']:.6f}, "
        f"d2H[2/(n+1)]_last={c4['d2_c20_last_exact']}={c4['d2_c20_last_float']:.6f} (==1/2-2/((n+3)(n+4)(n+5)))  OK\n"
    )
    out.write(
        f"C4b: quadratic CRT barrier u_n={c4['crt_a']}+n(n-1) coprime to M={c4['crt_modulus']} "
        f"for all 0<=n<{c4['crt_modulus']} with Delta^2 u_n == 2  OK\n"
    )
    out.write(
        f"C5: convergents of sum_{{k<11}} 1/2^(2^k): count={c5['convergent_count']} "
        f"(all hit u=1), 40/49 collapses at n={c5['w40_49_hit1_step']} "
        f"with |b_6/2^64 - 1|={c5['w40_49_err_n6_float']:.6f}  OK\n"
    )
    out.write("RESULT: PASS\n")


def run_planted_case(case_name):
    try:
        if case_name == "tight_harmonic_bound":
            # Direction-aware: tighten upper bound below true value (~0.49995) -> MUST fail!
            check_c4_bounded_jumps_and_k2(harmonic_upper_bound=Fraction(1, 3))
        elif case_name == "bad_ramp_d":
            # Wrong jump target d=2 on a d=1 ramp spec -> MUST fail!
            check_c3_plus_d_ramps(ramp_specs=[(2, 3, 15, 16)])
        elif case_name == "even_crt_a":
            # Even a=2 breaks coprimality to M=30030 -> MUST fail!
            check_c4_bounded_jumps_and_k2(crt_a_override=2)
        else:
            sys.stderr.write(f"unknown planted case: {case_name}\n")
            return EXIT_USAGE
    except Violation as exc:
        rec = dict(exc.record)
        rec["planted_case"] = case_name
        sys.stdout.write("VIOLATION: " + json.dumps(rec, sort_keys=True) + "\n")
        return EXIT_VIOLATION
    sys.stdout.write(f"FAIL: planted case {case_name} did not raise Violation\n")
    return EXIT_FAIL


def self_test():
    script_path = os.path.abspath(__file__)
    cases = ["tight_harmonic_bound", "bad_ramp_d", "even_crt_a"]
    for case in cases:
        proc = subprocess.run(
            [sys.executable, script_path, "--self-test-planted", case],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != EXIT_VIOLATION or "VIOLATION:" not in proc.stdout:
            sys.stdout.write(
                f"FAIL: planted case {case} exited {proc.returncode}, stdout={proc.stdout!r}\n"
            )
            return EXIT_FAIL
        sys.stdout.write(proc.stdout)
    # Positive control: restore valid parameters on the real verification functions
    try:
        check_c3_plus_d_ramps()
        check_c4_bounded_jumps_and_k2()
    except Violation as exc:
        sys.stdout.write("FAIL: positive control violated: " + json.dumps(exc.record) + "\n")
        return EXIT_FAIL
    sys.stdout.write("CONTROL_OK\n")
    return EXIT_OK


def main(argv):
    if len(argv) == 2 and argv[1] == "--self-test":
        return self_test()
    if len(argv) == 3 and argv[1] == "--self-test-planted":
        return run_planted_case(argv[2])
    if len(argv) != 1:
        sys.stderr.write(
            "usage: verify.py [--self-test | --self-test-planted CASE]\n"
        )
        return EXIT_USAGE
    out_dir = os.path.dirname(os.path.abspath(__file__))
    try:
        res = run_all_checks()
    except Violation as exc:
        sys.stdout.write("VIOLATION: " + json.dumps(exc.record, sort_keys=True) + "\n")
        sys.stdout.write("RESULT: FAIL\n")
        return EXIT_VIOLATION
    print_report(res)
    emit_constants(res, os.path.join(out_dir, "constants.json"))
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main(sys.argv))
