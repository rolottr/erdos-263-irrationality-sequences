#!/usr/bin/env python3
"""Finite rational-tail witnesses and exact divisibility checks for Erdős #263(i)."""

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
import sys

VIOLATION_EXIT = 10


def require(cond, tag, msg):
    if not cond:
        sys.stdout.write("VIOLATION: [%s] %s\n" % (tag, msg))
        sys.stdout.flush()
        raise SystemExit(VIOLATION_EXIT)


def exact_floor_div(num, den):
    return num // den


def exact_ceil_div(num, den):
    return -((-num) // den)


def fast_gcd(small_pos, big_pos):
    """Exact gcd(small_pos, big_pos) avoiding huge-int GCD when small_pos << big_pos."""
    if small_pos == 0:
        return big_pos
    return math.gcd(small_pos, big_pos % small_pos)


def float_ratio_to_pow2(val, exp2):
    """Human-readable float for val / 2^exp2 without overflowing float(val)."""
    bl = val.bit_length()
    if bl == 0:
        return 0.0
    shift = bl - 60
    if shift > 0:
        top = val >> shift
        return math.ldexp(float(top), shift - exp2)
    return math.ldexp(float(val), -exp2)


def get_eta_rational(mode, p_const, q_const, n):
    if mode == "const":
        return Fraction(p_const, q_const)
    if mode == "harmonic":
        return Fraction(1, n)
    if mode == "invsqrt":
        qe = 10000
        target = qe * qe
        pe = int(math.isqrt(target // n))
        while pe * pe * n < target:
            pe += 1
        if pe > 4000:
            pe = 4000
        return Fraction(pe, qe)
    raise ValueError("unknown mode: %s" % mode)


def step_valid_b_range(u, v, n, eta_n, eta_next):
    """Exact sound range [b_lo, b_hi] for b_n keeping b_n/A_n in [1-eta_n, 1+eta_n]
    and R_n = u/v - 1/b_n inside (1/((1+eta_next)*A_{n+1}), (1+2/A_{n+1})/((1-eta_next)*A_{n+1}))."""
    shift_a = 1 << n
    shift_A = 1 << (n + 1)

    p0, q0 = eta_n.numerator, eta_n.denominator
    p1, q1 = eta_next.numerator, eta_next.denominator

    b_lo = exact_ceil_div((q0 - p0) << shift_a, q0)
    b_hi = exact_floor_div((q0 + p0) << shift_a, q0)

    denom1 = ((q1 + p1) * u << shift_A) - q1 * v
    if denom1 <= 0:
        return 1, 0
    num1 = ((q1 + p1) * v) << shift_A
    b_lo_r = exact_floor_div(num1, denom1) + 1
    if b_lo_r > b_lo:
        b_lo = b_lo_r

    denom2 = ((q1 - p1) * u << (2 * shift_A)) - q1 * ((v << shift_A) + 2 * v)
    if denom2 > 0:
        num2 = ((q1 - p1) * v) << (2 * shift_A)
        b_hi_r = exact_ceil_div(num2, denom2) - 1
        if b_hi_r < b_hi:
            b_hi = b_hi_r

    return b_lo, b_hi


def replay_tail_witness(name, base_n, u0, v0, mode, p_const, q_const, expected_depth,
                        expected_u_seq, require_nondec=False, allow_sylvester=False):
    """Replay a reduced rational tail R_{base_n-1} = u0/v0 under exact sound enclosure,
    verifying exact reduced updates, universal b_{n+1} recurrence, P_k/L_k | G_k invariant,
    centered B_{n+1} identity, and exact terminal death at expected_depth."""
    require(math.gcd(u0, v0) == 1 and u0 >= 1 and v0 >= 1,
            "witness_init", "%s invalid start %d/%d" % (name, u0, v0))

    best_path = []

    def dfs(n, u, v, path):
        nonlocal best_path
        if len(path) > len(best_path):
            best_path = list(path)
        eta_n = get_eta_rational(mode, p_const, q_const, n)
        eta_next = get_eta_rational(mode, p_const, q_const, n + 1)
        b_lo, b_hi = step_valid_b_range(u, v, n, eta_n, eta_next)
        if b_lo > b_hi:
            return
        for b in range(b_lo, b_hi + 1):
            w = b * u - v
            if w <= 0:
                continue
            vb = v * b
            g = fast_gcd(w, vb)
            u_next = w // g
            v_next = vb // g
            if (not allow_sylvester) and u_next == 1:
                continue
            if require_nondec and u_next < u:
                continue
            path.append((n, u, v, b, w, g, u_next, v_next))
            dfs(n + 1, u_next, v_next, path)
            path.pop()

    dfs(base_n, u0, v0, [])

    require(len(best_path) == expected_depth,
            "witness_depth", "%s expected depth %d, got %d" % (name, expected_depth, len(best_path)))

    got_u_seq = [u0] + [step[6] for step in best_path]
    require(got_u_seq == expected_u_seq,
            "witness_u_seq", "%s expected u_seq %r, got %r" % (name, expected_u_seq, got_u_seq))

    unred_D = v0
    unred_U = u0
    prod_b = 1
    lcm_b = 1
    for idx, (n, u_prev, v_prev, b_n, w_n, g_n, u_n, v_n) in enumerate(best_path):
        require((b_n * u_prev - v_prev) == w_n, "w_def", "%s step n=%d w_n mismatch" % (name, n))
        require(w_n == g_n * u_n and v_prev * b_n == g_n * v_n,
                "reduced_step", "%s step n=%d reduced update mismatch" % (name, n))
        require(fast_gcd(u_n, v_n) == 1,
                "coprime_step", "%s step n=%d u_n, v_n not coprime" % (name, n))

        if n <= 11:
            unred_U = b_n * unred_U - unred_D
            unred_D = b_n * unred_D
            prod_b *= b_n
            lcm_b = (lcm_b * b_n) // math.gcd(lcm_b, b_n)
            G_k = fast_gcd(unred_U, unred_D)
            require(unred_U * v_n == unred_D * u_n,
                    "unreduced_ratio", "%s step n=%d unreduced mismatch" % (name, n))
            ratio_pl = prod_b // lcm_b
            require(G_k % ratio_pl == 0,
                    "pl_divides_G", "%s step n=%d P_k/L_k does not divide G_k" % (name, n))

        if idx + 1 < len(best_path):
            _, _, _, b_next, w_next, _, _, _ = best_path[idx + 1]
            delta_n = w_n - u_prev
            delta_next = w_next - u_n
            num_term = g_n * delta_next - b_n * b_n * delta_n
            require(num_term % w_n == 0,
                    "univ_div", "%s step n=%d w_n does not divide g_n*Delta_{n+1}-b_n^2*Delta_n" % (name, n))
            b_next_check = b_n * b_n - b_n + 1 + (num_term // w_n)
            require(b_next_check == b_next,
                    "univ_rec", "%s step n=%d universal recurrence mismatch" % (name, n))

            lhs_c = 4 * u_prev * u_n * w_n * b_next - 2 * u_prev * w_n * w_next
            t_cur = 2 * u_prev * b_n - w_n
            rhs_c = t_cur * t_cur * u_n + 2 * u_prev * w_n * w_next - w_n * w_n * u_n
            require(lhs_c == rhs_c,
                    "centered_id", "%s step n=%d centered recurrence mismatch" % (name, n))

    last_n, _, _, last_b, _, _, last_u, _ = best_path[-1]
    last_ratio_float = float_ratio_to_pow2(last_b, 1 << last_n)
    return len(best_path), last_u, last_ratio_float


def verify_small_exhaustive_slice(u_max=25, mutate_drop_one=False):
    """Independently replay the exact small slice NS_1A (n>=2, eta=1/4, u1 in [2, u_max])
    in pure Python to cross-check sound enclosure & Sylvester-collapse pruning."""
    base_n = 2
    a0 = 1 << (1 << base_n)
    p0, q0 = 1, 4
    ns_counts = {}
    sylv_counts = {}
    admissible = 0
    eta = Fraction(p0, q0)

    def dfs(n, u, v, depth):
        b_lo, b_hi = step_valid_b_range(u, v, n, eta, eta)
        if b_lo > b_hi:
            return
        for b in range(b_lo, b_hi + 1):
            w = b * u - v
            if w <= 0:
                continue
            vb = v * b
            g = fast_gcd(w, vb)
            u_next = w // g
            v_next = vb // g
            if u_next == 1:
                sylv_counts[depth + 1] = sylv_counts.get(depth + 1, 0) + 1
            else:
                ns_counts[depth + 1] = ns_counts.get(depth + 1, 0) + 1
                dfs(n + 1, u_next, v_next, depth + 1)

    for u in range(2, u_max + 1):
        v_lo = exact_floor_div(u * (q0 - p0) * a0 * a0, q0 * (a0 + 2)) + 1
        v_hi = exact_floor_div(u * (q0 + p0) * a0 - 1, q0)
        for v in range(v_lo, v_hi + 1):
            if math.gcd(u, v) != 1:
                continue
            admissible += 1
            ns_counts[0] = ns_counts.get(0, 0) + 1
            dfs(base_n, u, v, 0)

    if mutate_drop_one:
        admissible -= 1

    max_ns_depth = max(k for k, cnt in ns_counts.items() if cnt > 0)
    total_sylv = sum(sylv_counts.values())

    require(admissible == 1857, "slice_count", "admissible count %d != expected 1857" % admissible)
    require(ns_counts.get(max_ns_depth + 1, 0) == 0, "slice_exhaust", "expected 0 survivors past max_ns_depth")
    require(max_ns_depth == 6 and total_sylv == 306,
            "slice_stats", "expected max_depth=6 sylv=306, got %d, %d" % (max_ns_depth, total_sylv))
    return admissible, max_ns_depth, ns_counts.get(max_ns_depth, 0), total_sylv


def verify_linear_lattice_witness(u0=3, b0=65251, expected_len=20):
    """Replay the linear divisibility witness u_n = u0 + n, g_n = 1:
    - Full-precision integer replay for steps 0..6 (prime-persistence factorization & sub-dyadic collapse).
    - Exact progressive-modulus replay for all 20 steps plus terminal failure mod 23."""
    b = b0
    u = u0
    step5_ratio = None
    for step in range(7):
        require((b * b - 1) % u == 0, "linear_full_div", "full step=%d u=%d failed divisibility" % (step, u))
        q = (b * b - 1) // u
        b_next = b * b - b + 1 - q
        fact_num = (b - 1) * (u * b - b - 1)
        require(fact_num % u == 0 and (fact_num // u) == (b_next - 1),
                "linear_factor", "step=%d prime-persistence factorization failed" % step)
        if step == 5:
            a9 = 1 << (1 << 9)
            require(b * 10000 < a9, "linear_collapse", "expected b_9 * 10000 < 2^(2^9)")
            step5_ratio = float_ratio_to_pow2(b, 1 << 9)
        b = b_next
        u += 1

    cur_mod = 1
    for k in range(expected_len + 1):
        cur_mod *= (u0 + k)
    bm = b0 % cur_mod
    u = u0
    length = 0
    fail_rem = None
    for step in range(expected_len + 1):
        rem = (bm * bm - 1) % u
        if step < expected_len:
            require(rem == 0, "linear_div", "step=%d u=%d failed divisibility (rem=%d)" % (step, u, rem))
            b2 = (bm * bm) % cur_mod
            q_val = ((b2 - 1) % cur_mod) // u
            next_mod = cur_mod // u
            bm = (b2 - bm + 1 - q_val) % next_mod
            cur_mod = next_mod
            u += 1
            length += 1
        else:
            require(rem != 0, "linear_term", "step=%d expected failure at u=%d but divided!" % (step, u))
            fail_rem = rem

    require(length == expected_len and fail_rem == 22,
            "linear_len", "expected len=20 fail_rem=22, got %d, %r" % (length, fail_rem))
    return length, fail_rem, step5_ratio


def verify_crt_shadowing_witness(b1_seed=None):
    """Replay the coherent square-height CRT shadowing witness at N0=8, L=5."""
    H = [120670225, 204404209, 446265625, 20299695529, 20393268025, 59072816401, 75418890625]
    if b1_seed is None:
        b1_seed = 305278268823728280625776474593092133407656503603263804968120522998667239276463
    N0 = 8
    L = 5

    for idx, hv in enumerate(H):
        root = int(math.isqrt(hv))
        require(root * root == hv, "crt_square", "H[%d]=%d is not a square" % (idx, hv))
        p1, p2 = (5, 13) if (idx % 2 == 0) else (17, 29)
        rem = root
        c1 = 0
        while rem % p1 == 0:
            rem //= p1
            c1 += 1
        c2 = 0
        while rem % p2 == 0:
            rem //= p2
            c2 += 1
        require(rem == 1 and c1 >= 1 and c2 >= 1,
                "crt_smooth", "H[%d]=%d not in alternating smooth square set" % (idx, hv))
        if idx > 0:
            require(math.gcd(H[idx - 1], hv) == 1,
                    "crt_coprime", "H[%d] and H[%d] not coprime" % (idx - 1, idx))

    M_L = 1
    for j in range(1, L + 1):
        M_L *= H[j]
    m_bits = M_L.bit_length()
    eff_bits = m_bits - 2 * L
    require(eff_bits < (1 << N0) and eff_bits > (1 << (N0 - 1)),
            "crt_phase", "phase transition mismatch: eff_bits=%d vs 2^7=128, 2^8=256" % eff_bits)

    b_list = [b1_seed]
    for j in range(1, L + 1):
        b_cur = b_list[-1]
        num = b_cur * b_cur * H[j - 1] + H[j + 1]
        require(num % H[j] == 0,
                "crt_div", "H[%d]=%d does not divide b_%d^2*H[%d]+H[%d]" % (j, H[j], j, j - 1, j + 1))
        b_next = (num // H[j]) - b_cur
        require(b_next > 0, "crt_pos", "nonpositive b_%d" % (j + 1))
        b_list.append(b_next)

    cur_D = H[0] * b_list[0] - H[1]
    require(cur_D > 0, "crt_D0", "nonpositive D0")
    for j in range(1, L + 1):
        b_j = b_list[j - 1]
        require(H[j - 1] * b_j - cur_D == H[j], "crt_telescope", "telescoping mismatch at j=%d" % j)
        cur_D = cur_D * b_j

    exp_term = 1 << (N0 + L)
    a_term = 1 << exp_term
    b_term = b_list[-1]
    diff_term = abs(b_term - a_term)
    require(diff_term * 100000 < a_term, "crt_shadow", "terminal shadowing drift >= 1e-5")
    term_ratio = float_ratio_to_pow2(b_term, exp_term)
    return m_bits, eff_bits, term_ratio


def verify_local_one_step_and_discrete_identity(mutate_discrete=False):
    """Verify the one-step counterexample family and exact discrete L_n identity."""
    A = 1 << (1 << 4)
    for m in (4, 16, 100):
        D = (A - 1) * m - 1
        U_next = A * m - D
        D_next = A * D
        g = fast_gcd(U_next, D_next)
        require(U_next == m + 1 and g == 1,
                "local_even_m", "m=%d expected U_next=%d, g=1; got %d, %d" % (m, m + 1, U_next, g))
    for k in (3, 5, 8):
        m = (1 << k) - 1
        D = (A - 1) * m - 1
        U_next = A * m - D
        D_next = A * D
        g = fast_gcd(U_next, D_next)
        require(U_next == (1 << k) and g == (1 << k),
                "local_pow2_m", "k=%d expected complete cancellation g=%d; got %d" % (k, 1 << k, g))

    for n in (10, 50, 200):
        V_n = Fraction(3 * n + 7, 5)
        V_next = Fraction(3 * n + 11, 5)
        a_n = Fraction(1, n)
        L_n = Fraction(2 * n + 1, 7)
        f_n = V_n / n
        f_next = V_next / (n + 1)
        d_n = V_next - V_n
        L_next = L_n * (1 + a_n / (n + 1))
        B_n = (1 + a_n) * f_n
        lhs = f_next / L_next - f_n / L_n
        rhs = (d_n - B_n) / ((n + 1) * L_next)
        if mutate_discrete:
            rhs = rhs + Fraction(1, 1000000)
        require(lhs == rhs, "local_discrete", "discrete f/L identity mismatch at n=%d" % n)
    return True


def run_all_checks(plant_fault=None, quiet=False):

    w1_u = [2718, 5677, 174, 5, 6, 7, 8, 9, 10, 11, 12]
    w1_depth = 11 if plant_fault == "witness_depth" else 10
    d_harm, u_harm_end, r_harm_end = replay_tail_witness(
        "NS_1C_harmonic_witness", 2, 2718, 48683, "harmonic", 0, 0, w1_depth, w1_u
    )

    w2_u = [1879, 2520, 2081, 3213, 2203, 2473, 1515, 1561, 569, 661, 315, 191, 207]
    d_1a, _, r_1a_end = replay_tail_witness(
        "NS_1A_const_1_4", 2, 1879, 33181, "const", 1, 4, 12, w2_u
    )

    w3_u = [488, 539, 802, 797, 665, 457, 523, 139, 14, 13, 4, 5]
    d_1b, _, r_1b_end = replay_tail_witness(
        "NS_1B_const_1_5", 3, 488, 141469, "const", 1, 5, 11, w3_u
    )

    w4_u = [295, 484, 629, 519, 745, 829, 1221, 755, 236, 461, 223, 319, 67]
    d_1d, _, r_1d_end = replay_tail_witness(
        "NS_1D_invsqrt", 3, 295, 103651, "invsqrt", 0, 0, 12, w4_u
    )

    w5_u = [2010, 2093, 2754, 3889, 4209, 4709, 4765, 6229, 12067]
    d_1e, _, r_1e_end = replay_tail_witness(
        "NS_1E_nondec_1_3", 2, 2010, 36097, "const", 1, 3, 8, w5_u, require_nondec=True
    )

    slice_adm, slice_max_d, slice_top_cnt, slice_sylv = verify_small_exhaustive_slice(
        u_max=25, mutate_drop_one=(plant_fault == "slice_count")
    )

    lin_len_exp = 21 if plant_fault == "linear_len" else 20
    lin_len, lin_fail_rem, lin_step5_rat = verify_linear_lattice_witness(
        u0=3, b0=65251, expected_len=lin_len_exp
    )

    crt_seed = 305278268823728280625776474593092133407656503603263804968120522998667239276463
    if plant_fault == "crt_seed":
        crt_seed += 1
    crt_mbits, crt_eff_bits, crt_term_rat = verify_crt_shadowing_witness(b1_seed=crt_seed)

    verify_local_one_step_and_discrete_identity(
        mutate_discrete=(plant_fault == "local_discrete")
    )

    constants = {
        "NS1A_DEPTH": str(d_1a),
        "NS1B_DEPTH": str(d_1b),
        "NS1C_DEPTH": str(d_harm),
        "NS1C_WITNESS_R1": "2718/48683",
        "NS1C_WITNESS_END_U": str(u_harm_end),
        "NS1C_WITNESS_END_RATIO": "%.6f" % r_harm_end,
        "NS1D_DEPTH": str(d_1d),
        "NS1E_DEPTH": str(d_1e),
        "PY_SLICE_UMAX": "25",
        "PY_SLICE_ADMISSIBLE": str(slice_adm),
        "PY_SLICE_MAX_DEPTH": str(slice_max_d),
        "PY_SLICE_SYLV_ENTRIES": str(slice_sylv),
        "LINEAR_LENGTH": str(lin_len),
        "LINEAR_FAIL_MOD23": str(lin_fail_rem),
        "LINEAR_STEP5_RATIO": "%.8f" % lin_step5_rat,
        "CRT_L5_MOD_BITS": str(crt_mbits),
        "CRT_L5_EFF_BITS": str(crt_eff_bits),
        "CRT_L5_TERM_RATIO": "%.5f" % crt_term_rat,
    }

    if not quiet:
        print("Erdős #263(i) witness Verifier — Exact Replay Summary")
        print("  NS_1C witness R_1=2718/48683: depth=%d u_end=%d b_11/A_11=%.8f" % (d_harm, u_harm_end, r_harm_end))
        print("  NS_1A witness R_1=1879/33181: depth=%d b_13/A_13=%.8f" % (d_1a, r_1a_end))
        print("  NS_1B witness R_2=488/141469: depth=%d b_13/A_13=%.8f" % (d_1b, r_1b_end))
        print("  NS_1D witness R_2=295/103651: depth=%d b_14/A_14=%.8f" % (d_1d, r_1d_end))
        print("  NS_1E witness R_1=2010/36097: depth=%d b_9/A_9=%.8f" % (d_1e, r_1e_end))
        print("  Pure-Python slice (u1<=25, eta=1/4): admissible=%d max_ns_depth=%d top_cnt=%d sylv_entries=%d"
              % (slice_adm, slice_max_d, slice_top_cnt, slice_sylv))
        print("  Linear lattice u0=3, b0=65251: exact_len=%d fail_rem_mod23=%d b_9/A_9=%.8f"
              % (lin_len, lin_fail_rem, lin_step5_rat))
        print("  CRT shadowing N0=8, L=5: bits(M_5)=%d eff_bits=%d b_6/A_13=%.8f"
              % (crt_mbits, crt_eff_bits, crt_term_rat))
        print("  one-step counterexample & discrete f/L identity: OK")
        print("CONTROL_OK")
    return constants


def write_constants_file(path, constants):
    script_path = os.path.abspath(__file__)
    with open(script_path, "rb") as fh:
        sha = hashlib.sha256(fh.read()).hexdigest()
    payload = {
        "script": os.path.basename(script_path),
        "script_sha256": sha,
        "constants": constants,
    }
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2, sort_keys=True)
        fh.write("\n")


def run_self_test():
    """Invoke the real verifier functions directly on 5 direction-aware planted faults
    (verifying exit code 10 + VIOLATION:) and on the restored positive control."""
    faults = ["witness_depth", "slice_count", "linear_len", "crt_seed", "local_discrete"]
    for fault in faults:
        caught_code = None
        try:
            run_all_checks(plant_fault=fault, quiet=True)
        except SystemExit as exc:
            caught_code = exc.code
        require(caught_code == VIOLATION_EXIT,
                "self_test_fault", "fault=%s expected exit %d, got %r" % (fault, VIOLATION_EXIT, caught_code))
        print("  planted fault %-18s -> caught exit=%d" % (fault, caught_code))

    run_all_checks(plant_fault=None, quiet=False)
    print("SELF_TEST_PASS")
    return 0


def main():
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdős #263(i) witness.")
    parser.add_argument("--write-constants", metavar="PATH", help="Write constants.json to PATH.")
    parser.add_argument("--self-test", action="store_true", help="Run planted-fault & control calibration.")
    parser.add_argument("--plant-fault", metavar="NAME", help="Run with named planted fault (exits 10).")
    args = parser.parse_args()

    if args.self_test:
        raise SystemExit(run_self_test())

    constants = run_all_checks(plant_fault=args.plant_fault)
    if args.write_constants:
        write_constants_file(args.write_constants, constants)


if __name__ == "__main__":
    main()
