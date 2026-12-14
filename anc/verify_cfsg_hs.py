#!/usr/bin/env python3
"""Arithmetic checks for the Herzog–Schönheim paper by Samuil Petkov,
Hexagon 2612.01969, ancillary script adapted under CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/

This copy retains the submitted tests and checks interval endpoints as exact
rationals. The program writes its numerical summary next to this file.
The computations do not prove the hypotheses of the general Lean theorem.
"""

if not __debug__:
    raise SystemExit("Run without -O. These checks require Python assertions.")

import json
import math
import os
import sys
from fractions import Fraction
from itertools import permutations
from sympy import divisors, factorint, primerange
import mpmath
from mpmath.libmp import to_rational
from mpmath import iv

iv.dps = 40  # 40-digit verified interval arithmetic


def iv_lo(x):
    return Fraction(*to_rational(x._mpi_[0]))


def iv_hi(x):
    return Fraction(*to_rational(x._mpi_[1]))


def iv_lo_str(x, digits=12):
    return mpmath.nstr(mpmath.mpf(x._mpi_[0]), digits)


def iv_hi_str(x, digits=12):
    return mpmath.nstr(mpmath.mpf(x._mpi_[1]), digits)


def iv_frac(fr: Fraction):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def phi_mult_frac(M: int) -> Fraction:
    divs = divisors(M)
    return max(Fraction(sum(t for t in divs if t <= r), r) for r in range(1, M + 1))


def merge_fac(f1, f2):
    out = dict(f1)
    for p, e in f2.items():
        out[p] = out.get(p, 0) + e
    return out


def div_fac(f1, f2):
    out = dict(f1)
    for p, e in f2.items():
        out[p] = out.get(p, 0) - e
        assert out[p] >= 0, f"Factor division underflow at prime {p}"
        if out[p] == 0:
            del out[p]
    return out


def factor_qpow_minus1(q: int, k: int):
    if k == 1:
        return factorint(q - 1)
    if k % 2 == 0:
        return merge_fac(factor_qpow_minus1(q, k // 2), factorint(q ** (k // 2) + 1))
    return factorint(q ** k - 1)


def prime_powers(max_q: int):
    out = []
    for q in range(2, max_q + 1):
        f = factorint(q)
        if len(f) == 1:
            p, e = next(iter(f.items()))
            out.append((q, p, e))
    return out


def exact_div_tail_frac(fac, P: int, max_tau: int = 600000):
    tau = 1
    for e in fac.values():
        tau *= (e + 1)
    if tau > max_tau:
        return None
    primes = sorted(fac.items())
    small_sum = Fraction(0, 1)

    def dfs(idx, cur):
        nonlocal small_sum
        if idx == len(primes):
            small_sum += Fraction(1, cur)
            return
        p, e = primes[idx]
        v = cur
        for _ in range(e + 1):
            if v >= P:
                break
            dfs(idx + 1, v)
            v *= p

    dfs(0, 1)
    tot = Fraction(1, 1)
    for p, e in fac.items():
        tot *= Fraction(p ** (e + 1) - 1, (p - 1) * (p ** e))
    return tot - small_sum


def main():
    summary = {
        "iv_dps": 40,
        "status": "RUNNING",
        "failures": 0,
    }

    print("==========================================================================")
    print("1. ROSSER-SCHOENFELD (1962) LEMMA 3 CONSTANTS & PRIME TABLE (40-DIGIT IV)")
    print("==========================================================================")
    # Primes up to 120000 cover theta up to ~119000 (well above any finite-box log N).
    PRIMES = list(primerange(2, 120000))
    THETA_IV = []
    acc = iv.mpf(0)
    for p in PRIMES:
        acc += iv.log(iv.mpf(p))
        THETA_IV.append(acc)
    THETA_LO = [iv_lo(x) for x in THETA_IV]

    # Precompute Tier-2 Rankin interval prefix sums for the first 3000 primes (theta(27449) > 27000)
    # across 23 discrete alpha values a = 0.04, 0.08, ..., 0.92.
    # This makes EVERY Tier-2 check O(1) strictly in 40-digit mpmath.iv!
    PREFIX_K = 3000
    ALPHAS_STR = [f"{step / 100:.2f}" for step in range(4, 96, 4)]
    ALPHAS_IV = [iv.mpf(s) for s in ALPHAS_STR]
    TIER2_PREFIX_IV = []
    for a_iv in ALPHAS_IV:
        s_iv = 1 - a_iv
        pref = [iv.mpf(0)]
        cur = iv.mpf(0)
        for i in range(PREFIX_K):
            cur -= iv.log(1 - iv.mpf(PRIMES[i]) ** (-s_iv))
            pref.append(cur)
        TIER2_PREFIX_IV.append(pref)

    PRIMES_563 = [p for p in PRIMES if p <= 563]
    assert len(PRIMES_563) == 103
    theta_563 = sum(iv.log(iv.mpf(p)) for p in PRIMES_563)
    assert iv_lo(theta_563) > iv_hi(iv.mpf("0.84") * iv.mpf(563))

    ALPHA = iv.mpf("0.35")
    S_EXP = iv.mpf("0.65")
    P0 = iv.mpf(563)
    A_RS = iv.mpf("1.25506")  # Rosser-Schoenfeld (1962) Thm 1, Cor 1 (eq. 3.6)

    C_SMALL = sum(-iv.log(1 - iv.mpf(p) ** (-S_EXP)) for p in PRIMES_563)
    C0 = 1 / (1 - P0 ** (-S_EXP))
    DENOM = ALPHA - 1 / iv.log(P0)
    assert iv_lo(DENOM) > 0
    K_ALPHA = C0 * A_RS * (1 + S_EXP / DENOM)
    C_NEG = C0 * (
        iv.mpf(103) * (P0 ** (-S_EXP))
        + A_RS * S_EXP * (P0 ** ALPHA) / (DENOM * iv.log(P0))
    )
    C_CONST = C_SMALL - C_NEG
    H_AT_563 = C_CONST + K_ALPHA * (P0 ** ALPHA) / iv.log(P0)
    assert iv_lo(H_AT_563) > iv_hi(C_SMALL)

    print(
        f"  pi(563) = 103, theta(563) in [{iv_lo(theta_563):.6f}, {iv_hi(theta_563):.6f}] > 472.92 [IV-OK]"
    )
    print(
        f"  C_small <= {iv_hi(C_SMALL):.6f}, K_alpha <= {iv_hi(K_ALPHA):.6f}, "
        f"C_const <= {iv_hi(C_CONST):.6f}, H_tilde(563) - C_small >= {iv_lo(H_AT_563 - C_SMALL):.6f} > 0 [IV-OK]"
    )

    summary["lemma3_rs_constants"] = {
        "alpha": "0.35",
        "p0": 563,
        "pi_p0": 103,
        "theta_p0_lo": iv_lo_str(theta_563),
        "C_small_hi": iv_hi_str(C_SMALL),
        "K_alpha_hi": iv_hi_str(K_ALPHA),
        "C_neg_lo": iv_lo_str(C_NEG),
        "C_const_hi": iv_hi_str(C_CONST),
        "H_tilde_563_minus_C_small_lo": iv_lo_str(H_AT_563 - C_SMALL),
    }

    def H_tilde_iv(X_iv):
        # X^alpha / log(X) is strictly increasing for X >= exp(1/0.35) ~ 17.41 < 563.
        Xu = P0 if iv_hi(X_iv) <= 563 else X_iv.b
        return C_CONST + K_ALPHA * (Xu ** ALPHA) / iv.log(Xu)

    def F_tilde_iv(logN_iv, logP_iv, Mub_iv):
        return (
            -ALPHA * logP_iv
            + H_tilde_iv(logN_iv / iv.mpf("0.84"))
            + iv.log(2)
            + iv.mpf("0.5") * iv.log(Mub_iv)
        )

    def tier2_rankin_certified_iv(logN_iv, logP_iv):
        """Strictly certified 40-digit IV Tier-2 Rankin bound with explicit overflow guard."""
        assert iv_hi(logN_iv) < iv_lo(THETA_IV[-1]), (
            f"logN={iv_hi(logN_iv)} exceeded THETA[-1]={iv_lo(THETA_IV[-1])}!"
        )
        target_hi = iv_hi(logN_iv)
        lo, hi = 0, len(THETA_LO) - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if THETA_LO[mid] >= target_hi:
                hi = mid
            else:
                lo = mid + 1
        k = lo + 1
        assert iv_lo(THETA_IV[k - 1]) >= iv_hi(logN_iv), "THETA lower bound failed!"

        best_iv = None
        best_a = None
        if k <= PREFIX_K:
            for idx_a, a_iv in enumerate(ALPHAS_IV):
                lv = -a_iv * logP_iv + TIER2_PREFIX_IV[idx_a][k]
                if best_iv is None or iv_hi(lv) < iv_hi(best_iv):
                    best_iv = lv
                    best_a = ALPHAS_STR[idx_a]
        else:
            # Fallback if k > PREFIX_K (still strictly IV-certified!)
            for idx_a, a_iv in enumerate(ALPHAS_IV):
                s_iv = 1 - a_iv
                lv = -a_iv * logP_iv + TIER2_PREFIX_IV[idx_a][PREFIX_K]
                for i in range(PREFIX_K, k):
                    lv -= iv.log(1 - iv.mpf(PRIMES[i]) ** (-s_iv))
                if best_iv is None or iv_hi(lv) < iv_hi(best_iv):
                    best_iv = lv
                    best_a = ALPHAS_STR[idx_a]
        return iv.exp(best_iv), k, best_a

    def exact_fac_rankin_certified_iv(fac, P: int):
        """Float oracle picks optimal alpha; final bound strictly certified in 40-digit IV."""
        logP_f = math.log(P)
        best_f = 1e100
        best_a_str = "0.50"
        for step in range(2, 98, 2):
            a = step / 100.0
            s = 1.0 - a
            lv = -a * logP_f
            for p, e in fac.items():
                r = p ** (-s)
                lv += math.log((1.0 - r ** (e + 1)) / (1.0 - r))
            if lv < best_f:
                best_f = lv
                best_a_str = f"{a:.2f}"
        a_iv = iv.mpf(best_a_str)
        s_iv = 1 - a_iv
        lv_iv = -a_iv * iv.log(iv.mpf(P))
        for p, e in fac.items():
            r_iv = iv.mpf(p) ** (-s_iv)
            lv_iv += iv.log((1 - r_iv ** (e + 1)) / (1 - r_iv))
        return iv.exp(lv_iv), best_a_str

    print("\n==========================================================================")
    print("2. CLASSICAL QUADRANT MONOTONICITY (40-DIGIT IV)")
    print("==========================================================================")
    quadrants_summary = {}

    def verify_classical_quadrant(name, c1_s, c2_fn, c3_s, c4_s, b, r0, q0):
        c1 = iv.mpf(c1_s)
        c2_fr = c2_fn(r0)
        c2 = iv_frac(c2_fr)
        c3 = iv.mpf(c3_s)
        c4 = iv.mpf(c4_s)
        r = iv.mpf(r0)
        L0 = iv.log(iv.mpf(q0))
        logN0 = c1 * r * r * L0
        logP0 = c2 * r * L0 - c3
        M0 = c4 * (r ** b) * L0 / iv.log(2)
        val = F_tilde_iv(logN0, logP0, M0)
        g0 = (
            ((c1 / iv.mpf("0.84")) ** ALPHA)
            * (r ** (2 * ALPHA - 1))
            * (L0 ** (ALPHA - 1))
            / iv.log(P0)
        )
        dr_ub = -ALPHA * c2 + 2 * ALPHA * K_ALPHA * g0 + iv.mpf(b) / (2 * r * L0)
        dL_ub = -ALPHA * c2 + ALPHA * K_ALPHA * g0 + 1 / (2 * r * L0)
        assert iv_hi(val) < 0, f"{name} F_tilde failed: {val}"
        assert iv_hi(dr_ub) < 0, f"{name} dF/dr failed: {dr_ub}"
        assert iv_hi(dL_ub) < 0, f"{name} dF/dL failed: {dL_ub}"
        print(
            f"  [IV-PROVED] {name:15s} (r>={r0:2d}, q>={q0}): "
            f"F <= {iv_hi(val):+.6f} < 0, dr <= {iv_hi(dr_ub):+.6f} < 0, dL <= {iv_hi(dL_ub):+.6f} < 0"
        )
        quadrants_summary[name] = {
            "r0": r0,
            "q0": q0,
            "F_hi": iv_hi_str(val),
            "dr_hi": iv_hi_str(dr_ub),
            "dL_hi": iv_hi_str(dL_ub),
        }

    verify_classical_quadrant("PSL(n,q)",       "1.0", lambda r: Fraction(r - 1, r),     "0",   "2", 1, 54, 2)
    verify_classical_quadrant("PSU(n,q)",       "1.0", lambda r: Fraction(2 * r - 3, r), "0",   "2", 1, 21, 2)
    verify_classical_quadrant("PSp(2m,q)",      "2.1", lambda r: Fraction(2 * r - 2, r), "0",   "2", 0, 18, 2)
    verify_classical_quadrant("POmega(2m+1,q)", "2.1", lambda r: Fraction(2 * r - 1, r), "0",   "2", 0, 12, 3)
    verify_classical_quadrant("POmega+(2m,q)",  "2.0", lambda r: Fraction(2 * r - 2, r), "0",   "8", 0, 19, 2)
    verify_classical_quadrant("POmega-(2m,q)",  "2.0", lambda r: Fraction(2 * r - 2, r), "0.5", "8", 0, 20, 2)

    assert Fraction(2 * 18 * 18 + 18, 18 * 18) <= Fraction(21, 10)
    assert Fraction(2 * 12 * 12 + 12, 12 * 12) <= Fraction(21, 10)
    summary["classical_quadrants"] = quadrants_summary

    print("\n==========================================================================")
    print("3. CLASSICAL FINITE BOXES (100% 40-DIGIT IV & EXACT RATIONAL)")
    print("==========================================================================")

    def find_1D_proved_qcut_iv(D, E, c3_s, cM_s, q_min=2):
        D_iv, E_iv, c3_iv, cM_iv = iv.mpf(D), iv.mpf(E), iv.mpf(c3_s), iv.mpf(cM_s)

        def ok(q):
            L = iv.log(iv.mpf(q))
            fv = F_tilde_iv(D_iv * L, E_iv * L - c3_iv, cM_iv * L / iv.log(2))
            if iv_hi(fv) >= 0:
                return False
            dL = (
                -ALPHA * E_iv
                + ALPHA * K_ALPHA * ((D_iv / iv.mpf("0.84")) ** ALPHA) * (L ** (ALPHA - 1)) / iv.log(P0)
                + 1 / (2 * L)
            )
            return iv_hi(dL) < 0

        if ok(q_min):
            return q_min
        hi = max(q_min + 1, 4)
        while not ok(hi):
            hi *= 2
            assert hi < 10 ** 18
        lo = hi // 2
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid + 1
        assert ok(lo)
        return lo

    classical_boxes = {}

    def verify_classical_box(family_name, r_min, r_max, params_fn, build_fn):
        worst_t2 = 0.0
        worst_t2_id = None
        worst_t3_rk = 0.0
        worst_t3_rk_id = None
        worst_t3_ex = Fraction(0, 1)
        worst_t3_ex_id = None
        interval_logs = []
        total_pp = 0
        survivors = []

        for r in range(r_min, r_max + 1):
            D, E, c3_s, cM_s, q_min = params_fn(r)
            qc = find_1D_proved_qcut_iv(D, E, c3_s, cM_s, q_min=q_min)
            if qc <= q_min:
                continue
            if qc > 25000:
                q_cur = 25000
                D_iv, E_iv, c3_iv, cM_iv = iv.mpf(D), iv.mpf(E), iv.mpf(c3_s), iv.mpf(cM_s)
                n_ints = 0
                max_int_hi = 0.0
                while q_cur < qc:
                    q_nxt = min(qc, int(q_cur * 1.05) + 1)
                    logN_iv = D_iv * iv.log(iv.mpf(q_nxt))
                    logP_iv = E_iv * iv.log(iv.mpf(q_cur)) - c3_iv
                    M_iv = cM_iv * iv.log(iv.mpf(q_nxt)) / iv.log(2)
                    t2_iv, _, _ = tier2_rankin_certified_iv(logN_iv, logP_iv)
                    ub_iv = t2_iv * 2 * iv.sqrt(M_iv)
                    assert iv_hi(ub_iv) < 1, f"{family_name}({r}) interval [{q_cur},{q_nxt}] IV fail: {ub_iv}"
                    if iv_hi(ub_iv) > max_int_hi:
                        max_int_hi = iv_hi(ub_iv)
                    n_ints += 1
                    q_cur = q_nxt
                interval_logs.append(
                    {"r": r, "range": [25000, qc], "num_intervals": n_ints, "max_iv_hi": round(float(max_int_hi), 6)}
                )
                print(
                    f"    [IV-INTERVAL] {family_name} r={r}: certified [25000, {qc}) "
                    f"in {n_ints} intervals, max_iv_hi={max_int_hi:.6f} < 1"
                )
                q_loop_max = 25000
            else:
                q_loop_max = qc

            for q, p, f in prime_powers(q_loop_max - 1):
                if q < q_min:
                    continue
                if family_name == "POmega(2m+1,q)" and p == 2:
                    continue
                if family_name == "PSL(n,q)" and r == 4 and q == 2:
                    continue  # PSL(4,2) ≅ A_8
                if family_name == "PSU(n,q)" and r == 3 and q == 2:
                    continue  # solvable
                if family_name == "PSp(2m,q)" and r == 2 and q == 2:
                    continue  # PSp(4,2)' ≅ A_6
                total_pp += 1
                M, P, logN_exp, fac_fn = build_fn(r, q, p, f)
                pm_frac = phi_mult_frac(M)
                pm_iv = iv_frac(pm_frac)
                logN_iv = iv.mpf(logN_exp) * iv.log(iv.mpf(q))
                logP_iv = iv.log(iv.mpf(P))
                t2_iv, _, _ = tier2_rankin_certified_iv(logN_iv, logP_iv)
                prod_t2_iv = t2_iv * pm_iv
                if iv_hi(prod_t2_iv) < 1:
                    if iv_hi(prod_t2_iv) > worst_t2:
                        worst_t2 = iv_hi(prod_t2_iv)
                        worst_t2_id = (r, q)
                    continue
                fac = fac_fn()
                rk_iv, _ = exact_fac_rankin_certified_iv(fac, P)
                prod_rk_iv = rk_iv * pm_iv
                if iv_hi(prod_rk_iv) < 1:
                    if iv_hi(prod_rk_iv) > worst_t3_rk:
                        worst_t3_rk = iv_hi(prod_rk_iv)
                        worst_t3_rk_id = (r, q)
                    continue
                ex = exact_div_tail_frac(fac, P)
                if ex is not None and ex * pm_frac < 1:
                    if ex * pm_frac > worst_t3_ex:
                        worst_t3_ex = ex * pm_frac
                        worst_t3_ex_id = (r, q)
                    continue
                survivors.append((r, q, M, P))

        print(
            f"  [IV-PROVED] {family_name:15s}: checked={total_pp:5d}, "
            f"max_T2_iv={worst_t2:.6f}{worst_t2_id}, max_T3rk_iv={worst_t3_rk:.6f}{worst_t3_rk_id}, "
            f"max_T3ex={float(worst_t3_ex):.6f}{worst_t3_ex_id}, survivors={survivors}"
        )
        classical_boxes[family_name] = {
            "checked_prime_powers": total_pp,
            "interval_certifications": interval_logs,
            "max_T2_iv_hi": round(float(worst_t2), 6),
            "max_T2_id": list(worst_t2_id) if worst_t2_id else None,
            "max_T3rk_iv_hi": round(float(worst_t3_rk), 6),
            "max_T3rk_id": list(worst_t3_rk_id) if worst_t3_rk_id else None,
            "max_T3ex": str(worst_t3_ex),
            "max_T3ex_id": list(worst_t3_ex_id) if worst_t3_ex_id else None,
            "survivors": [list(s) for s in survivors],
        }
        return survivors

    def psl_build(n, q, p, f):
        d = math.gcd(n, q - 1)
        M = 2 * d * f
        P = (q ** n - 1) // (q - 1)

        def fac_fn():
            fac = {p: f * n * (n - 1) // 2}
            for k in range(2, n + 1):
                fac = merge_fac(fac, factor_qpow_minus1(q, k))
            return div_fac(fac, factorint(d))

        return M, P, n * n - 1, fac_fn

    def psu_build(n, q, p, f):
        d = math.gcd(n, q + 1)
        M = 2 * d * f
        if n == 3:
            P = 50 if q == 5 else (q ** 3 + 1)
        elif n == 4:
            P = 27 if q == 2 else (q + 1) * (q ** 3 + 1)
        elif n % 2 == 0 and q == 2:
            P = 2 ** (n - 1) * (2 ** n - 1) // 3  # Guest-Morris-Praeger-Spiga (2015) Table 4
        else:
            P = (q ** n - ((-1) ** n)) * (q ** (n - 1) - ((-1) ** (n - 1))) // (q * q - 1)

        def fac_fn():
            fac = {p: f * n * (n - 1) // 2}
            for k in range(2, n + 1):
                fac = merge_fac(fac, factorint(q ** k - ((-1) ** k)))
            return div_fac(fac, factorint(d))

        return M, P, n * n - 1, fac_fn

    def psp_build(m, q, p, f):
        d = math.gcd(2, q - 1)
        M = (2 * f) if (m == 2 and p == 2) else (d * f)
        if m == 2 and q == 3:
            P = 27
        elif q == 2:
            P = 2 ** (m - 1) * (2 ** m - 1)
        else:
            P = (q ** (2 * m) - 1) // (q - 1)

        def fac_fn():
            fac = {p: f * m * m}
            for k in range(1, m + 1):
                fac = merge_fac(fac, factor_qpow_minus1(q, 2 * k))
            return div_fac(fac, factorint(d))

        return M, P, m * (2 * m + 1), fac_fn

    def pob_build(m, q, p, f):
        M = 2 * f
        # Guest-Morris-Praeger-Spiga (2015) Table 4: P(POmega(2m+1,3)) = 3^m (3^m - 1) / 2
        P = 3 ** m * (3 ** m - 1) // 2 if q == 3 else (q ** (2 * m) - 1) // (q - 1)

        def fac_fn():
            fac = {p: f * m * m}
            for k in range(1, m + 1):
                fac = merge_fac(fac, factor_qpow_minus1(q, 2 * k))
            return div_fac(fac, {2: 1})

        return M, P, m * (2 * m + 1), fac_fn

    def podp_build(m, q, p, f):
        d = math.gcd(4, q ** m - 1)
        g = 6 if m == 4 else 2
        M = d * g * f
        if q == 2:
            P = 2 ** (m - 1) * (2 ** m - 1)
        elif q == 3:
            P = 3 ** (m - 1) * (3 ** m - 1) // 2  # Guest-Morris-Praeger-Spiga (2015) Table 4
        else:
            P = (q ** m - 1) * (q ** (m - 1) + 1) // (q - 1)

        def fac_fn():
            fac = {p: f * m * (m - 1)}
            fac = merge_fac(fac, factor_qpow_minus1(q, m))
            for k in range(1, m):
                fac = merge_fac(fac, factor_qpow_minus1(q, 2 * k))
            return div_fac(fac, factorint(d))

        return M, P, m * (2 * m - 1), fac_fn

    def podm_build(m, q, p, f):
        d = math.gcd(4, q ** m + 1)
        M = d * 2 * f
        P = (q ** m + 1) * (q ** (m - 1) - 1) // (q - 1)

        def fac_fn():
            fac = {p: f * m * (m - 1)}
            fac = merge_fac(fac, factorint(q ** m + 1))
            for k in range(1, m):
                fac = merge_fac(fac, factor_qpow_minus1(q, 2 * k))
            return div_fac(fac, factorint(d))

        return M, P, m * (2 * m - 1), fac_fn

    s_psl = verify_classical_box("PSL(n,q)", 3, 53, lambda n: (n * n - 1, n - 1, "0", str(2 * n), 2), psl_build)
    s_psu = verify_classical_box(
        "PSU(n,q)",
        3,
        20,
        lambda n: (8, 3, "0", "6", 3) if n == 3 else ((15, 4, "0", "8", 2) if n == 4 else (n * n - 1, 2 * n - 3, "0", str(2 * n), 2)),
        psu_build,
    )
    s_psp = verify_classical_box("PSp(2m,q)", 2, 17, lambda m: (m * (2 * m + 1), 2 * m - 2, "0", "2", 2), psp_build)
    s_pob = verify_classical_box("POmega(2m+1,q)", 3, 11, lambda m: (m * (2 * m + 1), 2 * m - 1, "0", "2", 3), pob_build)
    s_podp = verify_classical_box("POmega+(2m,q)", 4, 18, lambda m: (m * (2 * m - 1), 2 * m - 2, "0", "24" if m == 4 else "8", 2), podp_build)
    s_podm = verify_classical_box("POmega-(2m,q)", 4, 19, lambda m: (m * (2 * m - 1), 2 * m - 2, "0.5", "8", 2), podm_build)

    assert [s[:2] for s in s_psl] == [(3, 4), (11, 2), (12, 2), (13, 2), (14, 2)], f"Unexpected PSL survivors: {s_psl}"
    assert s_psu == [] and s_psp == [] and s_pob == [] and s_podp == [] and s_podm == []
    summary["classical_boxes"] = classical_boxes

    print("\n==========================================================================")
    print("4. ALL 10 EXCEPTIONAL FAMILIES (TRUE VASILYEV P(S) & EXACT FACTORIZATIONS)")
    print("==========================================================================")

    def fac_E7(q):
        p, f = next(iter(factorint(q).items()))
        d = math.gcd(2, q - 1)
        fac = {p: 63 * f}
        for k in [2, 6, 8, 10, 12, 14, 18]:
            fac = merge_fac(fac, factor_qpow_minus1(q, k))
        return div_fac(fac, factorint(d))

    def fac_E8(q):
        p, f = next(iter(factorint(q).items()))
        fac = {p: 120 * f}
        for k in [2, 8, 12, 14, 18, 20, 24, 30]:
            fac = merge_fac(fac, factor_qpow_minus1(q, k))
        return fac

    exc_families = [
        ("2B2(q)", 5, 2, "0", "1", 8,
         lambda q: q * q + 1,
         lambda q: merge_fac({2: 2 * int(round(math.log2(q)))}, merge_fac(factorint(q * q + 1), factorint(q - 1))),
         lambda q: int(round(math.log2(q))), "odd2"),
        ("2G2(q)", 7, 3, "0", "1", 27,
         lambda q: q ** 3 + 1,
         lambda q: merge_fac({3: 3 * int(round(math.log(q, 3)))}, merge_fac(factorint(q ** 3 + 1), factorint(q - 1))),
         lambda q: int(round(math.log(q, 3))), "odd3"),
        ("G2(q)", 14, 5, "0", "2", 3,
         lambda q: 351 if q == 3 else (416 if q == 4 else (q ** 6 - 1) // (q - 1)),
         lambda q: merge_fac({next(iter(factorint(q).keys())): 6 * next(iter(factorint(q).values()))}, merge_fac(factor_qpow_minus1(q, 2), factor_qpow_minus1(q, 6))),
         lambda q: (2 if 3 in factorint(q) else 1) * next(iter(factorint(q).values())), "all"),
        ("3D4(q)", 28, 9, "0", "3", 2,
         lambda q: (q ** 8 + q ** 4 + 1) * (q + 1),
         lambda q: merge_fac({next(iter(factorint(q).keys())): 12 * next(iter(factorint(q).values()))}, merge_fac(factorint(q ** 8 + q ** 4 + 1), merge_fac(factor_qpow_minus1(q, 6), factor_qpow_minus1(q, 2)))),
         lambda q: 3 * next(iter(factorint(q).values())), "all"),
        ("2F4(q)", 26, 10, "0", "1", 8,
         lambda q: (q ** 6 + 1) * (q ** 3 + 1) * (q + 1),
         lambda q: merge_fac({2: 12 * int(round(math.log2(q)))}, merge_fac(factorint(q ** 6 + 1), merge_fac(factor_qpow_minus1(q, 4), merge_fac(factorint(q ** 3 + 1), factorint(q - 1))))),
         lambda q: int(round(math.log2(q))), "odd2"),
        ("F4(q)", 52, 15, "0", "2", 2,
         lambda q: (q ** 12 - 1) * (q ** 4 + 1) // (q - 1),
         lambda q: merge_fac({next(iter(factorint(q).keys())): 24 * next(iter(factorint(q).values()))}, merge_fac(factor_qpow_minus1(q, 2), merge_fac(factor_qpow_minus1(q, 6), merge_fac(factor_qpow_minus1(q, 8), factor_qpow_minus1(q, 12))))),
         lambda q: (2 if 2 in factorint(q) else 1) * next(iter(factorint(q).values())), "all"),
        ("E6(q)", 78, 16, "0", "6", 2,
         lambda q: (q ** 9 - 1) * (q ** 8 + q ** 4 + 1) // (q - 1),
         lambda q: div_fac(merge_fac({next(iter(factorint(q).keys())): 36 * next(iter(factorint(q).values()))}, merge_fac(factor_qpow_minus1(q, 2), merge_fac(factor_qpow_minus1(q, 5), merge_fac(factor_qpow_minus1(q, 6), merge_fac(factor_qpow_minus1(q, 8), merge_fac(factor_qpow_minus1(q, 9), factor_qpow_minus1(q, 12))))))), factorint(math.gcd(3, q - 1))),
         lambda q: 2 * math.gcd(3, q - 1) * next(iter(factorint(q).values())), "all"),
        # True Vasilyev (1998): P(2E6(q)) = (q^12 - 1)(q^4 + 1)(q^6 - q^3 + 1)/(q - 1) ~ q^21
        ("2E6(q)", 78, 21, "0", "6", 2,
         lambda q: (q ** 12 - 1) * (q ** 4 + 1) * (q ** 6 - q ** 3 + 1) // (q - 1),
         lambda q: div_fac(merge_fac({next(iter(factorint(q).keys())): 36 * next(iter(factorint(q).values()))}, merge_fac(factor_qpow_minus1(q, 2), merge_fac(factorint(q ** 5 + 1), merge_fac(factor_qpow_minus1(q, 6), merge_fac(factor_qpow_minus1(q, 8), merge_fac(factorint(q ** 9 + 1), factor_qpow_minus1(q, 12))))))), factorint(math.gcd(3, q + 1))),
         lambda q: 2 * math.gcd(3, q + 1) * next(iter(factorint(q).values())), "all"),
        ("E7(q)", 133, 27, "0", "2", 2,
         lambda q: (q ** 14 - 1) * (q ** 9 + 1) * (q ** 5 + 1) // (q - 1),
         fac_E7,
         lambda q: math.gcd(2, q - 1) * next(iter(factorint(q).values())), "all"),
        # True Vasilyev (1997): P(E8(q)) = (q^10 + 1)(q^24 - 1)(q^30 - 1)/((q - 1)(q^6 - 1)) ~ q^57
        ("E8(q)", 248, 57, "0", "1", 2,
         lambda q: (q ** 10 + 1) * (q ** 24 - 1) * (q ** 30 - 1) // ((q - 1) * (q ** 6 - 1)),
         fac_E8,
         lambda q: next(iter(factorint(q).values())), "all"),
    ]

    assert (2 ** 12 - 1) * (2 ** 4 + 1) * (2 ** 6 - 2 ** 3 + 1) // (2 - 1) == 3968055
    exc_summary = {}
    for name, D, E, c3_s, cM_s, qmin, pfn, fac_fn, out_fn, mode in exc_families:
        qc = find_1D_proved_qcut_iv(D, E, c3_s, cM_s, q_min=qmin)
        qs = []
        if mode == "odd2":
            k = 1
            while 2 ** (2 * k + 1) < qc:
                qs.append(2 ** (2 * k + 1))
                k += 1
        elif mode == "odd3":
            k = 1
            while 3 ** (2 * k + 1) < qc:
                qs.append(3 ** (2 * k + 1))
                k += 1
        else:
            for q, _, _ in prime_powers(max(qmin, qc) - 1):
                if q >= qmin:
                    qs.append(q)
        worst_hi = 0.0
        for q in qs:
            P = pfn(q)
            M = out_fn(q)
            pm = phi_mult_frac(M)
            fac = fac_fn(q)
            logN_exact = sum(e * iv.log(iv.mpf(p)) for p, e in fac.items())
            assert iv_hi(logN_exact) < iv_lo(D * iv.log(iv.mpf(q)))
            rk_iv, _ = exact_fac_rankin_certified_iv(fac, P)
            prod_iv = rk_iv * iv_frac(pm)
            if iv_hi(prod_iv) < 1:
                if iv_hi(prod_iv) > worst_hi:
                    worst_hi = iv_hi(prod_iv)
                continue
            ex = exact_div_tail_frac(fac, P)
            assert ex is not None and ex * pm < 1, f"{name}({q}) FAILED!"
            if ex * pm > worst_hi:
                worst_hi = ex * pm
        print(f"  [IV-PROVED] {name:8s}: q_cut={qc:<7d}, checked={len(qs):2d}, worst_iv_hi={worst_hi:.6f} < 1")
        exc_summary[name] = {"q_cut": qc, "checked": len(qs), "worst_iv_hi": round(float(worst_hi), 6)}

    # Explicit verification of E7(2) and E8(2) directly via exact factorizations (not dummy!)
    for label, idx_e in [("2E6(2)", 7), ("E7(2)", 8), ("E8(2)", 9)]:
        _, _, _, _, _, _, pfn, fac_fn, out_fn, _ = exc_families[idx_e]
        P, M, fac = pfn(2), out_fn(2), fac_fn(2)
        rk_iv, ba = exact_fac_rankin_certified_iv(fac, P)
        pm = phi_mult_frac(M)
        prod_iv = rk_iv * iv_frac(pm)
        assert iv_hi(prod_iv) < 1
        print(f"    [EXACT-FAC-IV] {label}: P={P}, |Out|={M}, Phi={pm}, Rankin*Phi <= {iv_hi(prod_iv):.6f} < 1 (a={ba})")
    summary["exceptional_families"] = exc_summary

    print("\n==========================================================================")
    print("5. PSL(2, q) DICKSON + ROBIN (CONVEXITY + DEDUP 135<=192 + IV) & q<=105")
    print("==========================================================================")
    # Brute-force verify deduplicated subgroup-order sum of A_4, S_4, A_5 == 135 <= 192:
    def all_subgroup_orders_perm(perms_list, n_deg):
        id_e = tuple(range(n_deg))
        idx = {p: i for i, p in enumerate(perms_list)}
        mt = [[idx[tuple(perms_list[i][perms_list[j][k]] for k in range(n_deg))] for j in range(len(perms_list))] for i in range(len(perms_list))]
        id0 = idx[id_e]

        def closure(gens):
            res = {id0}
            st = [id0]
            while st:
                x = st.pop()
                for g in gens:
                    z = mt[x][g]
                    if z not in res:
                        res.add(z)
                        st.append(z)
            return frozenset(res)

        cycs = []
        seen = set()
        for g in range(len(perms_list)):
            if g == id0:
                continue
            c = closure([g])
            if c not in seen:
                seen.add(c)
                cycs.append(g)
        subs = {frozenset([id0]): ()}
        fr = [(frozenset([id0]), ())]
        while fr:
            H, gs = fr.pop()
            if len(H) == len(perms_list):
                continue
            for g in cycs:
                if g not in H:
                    K = closure(gs + (g,))
                    if K not in subs:
                        subs[K] = gs + (g,)
                        fr.append((K, gs + (g,)))
        return sorted({len(H) for H in subs}), len(subs)

    def is_even(p):
        return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2 == 0

    S4_p = list(permutations(range(4)))
    A4_p = [p for p in S4_p if is_even(p)]
    A5_p = [p for p in permutations(range(5)) if is_even(p)]
    ord_A4, _ = all_subgroup_orders_perm(A4_p, 4)
    ord_S4, _ = all_subgroup_orders_perm(S4_p, 4)
    ord_A5, _ = all_subgroup_orders_perm(A5_p, 5)
    dedup_exc = sorted(set(ord_A4) | set(ord_S4) | set(ord_A5))
    assert dedup_exc == [1, 2, 3, 4, 5, 6, 8, 10, 12, 24, 60]
    assert sum(dedup_exc) == 135 and 135 <= 192
    print(f"  [BRUTE-FORCE] Dedup subgroup orders(A4, S4, A5) = {dedup_exc}, sum = {sum(dedup_exc)} <= 192 [OK]")

    E_GAMMA = iv.exp(iv.euler)

    def robin_iv(n_iv):
        ll = iv.log(iv.log(n_iv))
        return E_GAMMA * ll + iv.mpf("0.6483") / ll

    # Convexity proof: f(y) = e^gamma * y + 0.6483 / y has f''(y) = 1.2966 / y^3 > 0 on (0, inf).
    # Hence max_{y in [log log 6, log log(q^1.5)]} f(y) = max(f(log log 6), f(log log(q^1.5))).
    f_at_6 = robin_iv(iv.mpf(6))
    f_at_105_15 = robin_iv(iv.mpf(105) ** iv.mpf("1.5"))
    assert iv_hi(f_at_6) < iv_lo(f_at_105_15)
    print(
        f"  [IV-CONVEXITY] f(log log 6) <= {iv_hi(f_at_6):.6f} < "
        f"{iv_lo(f_at_105_15):.6f} <= f(log log 105^1.5) [OK]"
    )

    q_iv = iv.mpf(105)
    f_iv = iv.log(q_iv) / iv.log(2)
    ll_lo = iv.log(iv.log(q_iv - 1))
    rob_ub = E_GAMMA * iv.log(iv.log(q_iv + 1)) + iv.mpf("0.6483") / ll_lo
    rob_sub = E_GAMMA * iv.log(iv.log(q_iv ** iv.mpf("1.5") + 3)) + iv.mpf("0.6483") / iv.log(iv.log(iv.mpf(104) ** iv.mpf("1.5")))
    s_borel = 2 / (q_iv + 1) * rob_ub
    s_dih = 6 / (q_iv * (q_iv - 1)) * rob_ub
    s_sub = (2 * iv.sqrt(f_iv)) * (4 / (q_iv ** iv.mpf("1.5"))) * rob_sub
    s_exc = 384 / (q_iv * (q_iv * q_iv - 1))  # 2 * 192 / (q(q^2-1)) >= 2 * 135 / (q(q^2-1))
    dk_105 = (s_borel + s_dih + s_sub + s_exc) * 2 * iv.sqrt(2 * f_iv)
    assert iv_hi(dk_105) < 1
    print(f"  [IV-PROVED] PSL(2, q >= 105) Dickson-Robin bound at q=105: <= {iv_hi(dk_105):.6f} < 1 [OK]")

    worst_psl2 = Fraction(0, 1)
    worst_psl2_q = None
    psl2_count = 0
    for q0, _, f in prime_powers(105):
        if q0 in (2, 3, 4, 5, 9):
            continue
        psl2_count += 1
        d = math.gcd(2, q0 - 1)
        M = d * f
        P = 7 if q0 == 7 else (11 if q0 == 11 else q0 + 1)
        fac = merge_fac(factorint(q0), factorint((q0 * q0 - 1) // d))
        ex = exact_div_tail_frac(fac, P)
        pm = phi_mult_frac(M)
        assert ex is not None and ex * pm < 1, f"PSL(2,{q0}) FAILED!"
        if ex * pm > worst_psl2:
            worst_psl2 = ex * pm
            worst_psl2_q = q0
    print(
        f"  [EXACT RATIONAL] All {psl2_count} prime powers 7 <= q <= 105 (q!=9) PASS! "
        f"Worst: q={worst_psl2_q}, prod={worst_psl2} ({float(worst_psl2):.6f}) < 1"
    )
    summary["psl2"] = {
        "dedup_exc_orders": dedup_exc,
        "dedup_exc_sum": 135,
        "f_loglog_6_hi": iv_hi_str(f_at_6),
        "f_loglog_105_15_lo": iv_lo_str(f_at_105_15),
        "dickson_robin_105_hi": iv_hi_str(dk_105),
        "small_q_count": psl2_count,
        "small_q_worst_q": worst_psl2_q,
        "small_q_worst_frac": str(worst_psl2),
    }

    print("\n==========================================================================")
    print("6. BRUTE-FORCE SUBGROUP LATTICE: A_6 (501 SUBGROUPS) & 2^4 : A_5")
    print("==========================================================================")
    A6_p = [p for p in permutations(range(6)) if is_even(p)]
    ord_A6, total_sub_A6 = all_subgroup_orders_perm(A6_p, 6)
    indices_A6 = sorted([360 // o for o in ord_A6 if o < 360])
    assert total_sub_A6 == 501
    assert indices_A6 == [6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360]
    sig_A6 = sum(Fraction(1, d) for d in indices_A6)
    assert sig_A6 == Fraction(11, 20) and sig_A6 * Fraction(7, 4) == Fraction(77, 80)
    print(f"  [BRUTE-FORCE] A_6: {total_sub_A6} subgroups, proper indices={indices_A6}, Sigma*Phi(4)=77/80 < 1 [OK]")

    # 2^4 : A_5 (maximal subgroup of index 21 in PSL(3, 4)) via SL(2, 4) acting on F_4^2 = F_2^4:
    f4_add = [[a ^ b for b in range(4)] for a in range(4)]
    f4_mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    sl24 = [
        (a, b, c, d)
        for a in range(4)
        for b in range(4)
        for c in range(4)
        for d in range(4)
        if f4_add[f4_mul[a][d]][f4_mul[b][c]] == 1
    ]
    assert len(sl24) == 60

    def apply_mat(M, v):
        a, b, c, d = M
        v0, v1 = v
        return (f4_add[f4_mul[a][v0]][f4_mul[b][v1]], f4_add[f4_mul[c][v0]][f4_mul[d][v1]])

    def mat_mul(M1, M2):
        a1, b1, c1, d1 = M1
        a2, b2, c2, d2 = M2
        return (
            f4_add[f4_mul[a1][a2]][f4_mul[b1][c2]],
            f4_add[f4_mul[a1][b2]][f4_mul[b1][d2]],
            f4_add[f4_mul[c1][a2]][f4_mul[d1][c2]],
            f4_add[f4_mul[c1][b2]][f4_mul[d1][d2]],
        )

    sl_idx = {M: i for i, M in enumerate(sl24)}
    sl_mt = [[sl_idx[mat_mul(sl24[i], sl24[j])] for j in range(60)] for i in range(60)]
    sl_id = sl_idx[(1, 0, 0, 1)]

    def sl_closure(gens):
        res = {sl_id}
        st = [sl_id]
        while st:
            x = st.pop()
            for g in gens:
                z = sl_mt[x][g]
                if z not in res:
                    res.add(z)
                    st.append(z)
        return frozenset(res)

    subs_A5 = {frozenset([sl_id]): ()}
    fr = [(frozenset([sl_id]), ())]
    while fr:
        H, gs = fr.pop()
        if len(H) == 60:
            continue
        for g in range(60):
            if g not in H:
                K = sl_closure(gs + (g,))
                if K not in subs_A5:
                    subs_A5[K] = gs + (g,)
                    fr.append((K, gs + (g,)))

    vecs = [(v0, v1) for v0 in range(4) for v1 in range(4)]
    subspaces = {frozenset([(0, 0)])}
    sfr = [frozenset([(0, 0)])]
    while sfr:
        W = sfr.pop()
        if len(W) == 16:
            continue
        for v in vecs:
            if v not in W:
                W2 = frozenset(W | {(f4_add[w[0]][v[0]], f4_add[w[1]][v[1]]) for w in W})
                if W2 not in subspaces:
                    subspaces.add(W2)
                    sfr.append(W2)

    possible_indices_lt16 = set()
    for L in subs_A5:
        a = 60 // len(L)
        if a >= 16:
            continue
        L_mats = [sl24[i] for i in L]
        for W in subspaces:
            b = 16 // len(W)
            if a * b == 1 or a * b >= 16:
                continue
            if all(apply_mat(M, w) in W for M in L_mats for w in W):
                possible_indices_lt16.add(a * b)
    assert possible_indices_lt16.issubset({5, 6, 10, 12, 15})
    print(
        f"  [BRUTE-FORCE] 2^4:A_5 ({len(subs_A5)} subgroups of A_5, {len(subspaces)} subspaces of F_2^4): "
        f"proper indices < 16 = {sorted(possible_indices_lt16)} <= {{5,6,10,12,15}} [OK]"
    )

    fac_34 = {2: 6, 3: 2, 5: 1, 7: 1}
    sig_34 = sum(Fraction(1, d) for d in [21, 56, 105, 120, 126, 210, 252, 280, 315]) + exact_div_tail_frac(fac_34, 336)
    prod_34 = sig_34 * phi_mult_frac(12)
    assert prod_34 < 1
    print(f"  [EXACT RATIONAL] PSL(3, 4): Sigma*Phi(12) <= {prod_34} ({float(prod_34):.6f}) < 1 [OK]")

    print("\n==========================================================================")
    print("7. PSL(11..14, 2) SECOND-INDEX JUMP & ALL 12 |Out|=2 SPORADICS + TITS")
    print("==========================================================================")
    psl2n_summary = {}
    for n in [11, 12, 13, 14]:
        fac = {2: n * (n - 1) // 2}
        for k in range(2, n + 1):
            fac = merge_fac(fac, factor_qpow_minus1(2, k))
        P1 = 2 ** n - 1
        P2 = (2 ** n - 1) * (2 ** (n - 1) - 1) // 3
        rk_iv, ba = exact_fac_rankin_certified_iv(fac, P2)
        tot_iv = (iv.mpf(1) / iv.mpf(P1) + rk_iv) * iv.mpf("1.5")
        assert iv_hi(tot_iv) < 1
        print(f"  [IV-PROVED] PSL({n:2d}, 2): P1={P1}, P2={P2}, (1/P1 + Rankin(P2))*3/2 <= {iv_hi(tot_iv):.6f} < 1 (a={ba})")
        psl2n_summary[f"PSL({n},2)"] = {"P1": P1, "P2": P2, "alpha": ba, "bound_iv_hi": iv_hi_str(tot_iv)}

    # Exact ATLAS maximal-subgroup list for M22 (8 classes): 22, 77, 176 (x2), 231, 330, 616, 672.
    # Exact ATLAS maximal-subgroup list for M12: only index < 132 are M11 (12) and M10.2 (66).
    sporadic_atlas = [
        ("M12",     95040,                     {2: 6, 3: 3, 5: 1, 11: 1},                                    [12, 66],                 132),
        ("M22",     443520,                    {2: 7, 3: 2, 5: 1, 7: 1, 11: 1},                              [22, 77, 176, 231, 330],  462),
        ("J2",      604800,                    {2: 7, 3: 3, 5: 2, 7: 1},                                     [],                       100),
        ("HS",      44352000,                  {2: 9, 3: 2, 5: 3, 7: 1, 11: 1},                              [],                       100),
        ("J3",      50232960,                  {2: 7, 3: 5, 5: 1, 17: 1, 19: 1},                             [],                       6156),
        ("McL",     898128000,                 {2: 7, 3: 6, 5: 3, 7: 1, 11: 1},                              [],                       275),
        ("He",      4030387200,                {2: 10, 3: 3, 5: 2, 7: 3, 17: 1},                             [],                       2058),
        ("Suz",     448345497600,              {2: 13, 3: 7, 5: 2, 7: 1, 11: 1, 13: 1},                      [],                       1782),
        ("O'N",     460815505920,              {2: 9, 3: 4, 5: 1, 7: 3, 11: 1, 19: 1, 31: 1},                [],                       122760),
        ("Fi22",    64561751654400,            {2: 17, 3: 9, 5: 2, 7: 1, 11: 1, 13: 1},                      [],                       3510),
        ("HN",      273030912000000,           {2: 14, 3: 6, 5: 6, 7: 1, 11: 1, 19: 1},                      [],                       1140000),
        ("Fi24'",   1255205709190661721292800, {2: 21, 3: 16, 5: 2, 7: 3, 11: 1, 13: 1, 17: 1, 23: 1, 29: 1}, [],                      306936),
        ("2F4(2)'", 17971200,                  {2: 11, 3: 3, 5: 2, 13: 1},                                   [],                       1600),
    ]
    sporadic_summary = {}
    for name, order_true, fac, small, P_tail in sporadic_atlas:
        prod_fac = 1
        for p, e in fac.items():
            prod_fac *= p ** e
        assert prod_fac == order_true, f"{name} order mismatch!"
        sig = sum(Fraction(1, d) for d in small) + exact_div_tail_frac(fac, P_tail)
        val = sig * Fraction(3, 2)
        assert val < 1, f"{name} FAILED!"
        print(f"  [EXACT RATIONAL] {name:8s}: |S|={order_true}, Sigma*3/2 <= {float(val):.6f} < 1")
        sporadic_summary[name] = {"order": order_true, "P_tail": P_tail, "small_indices": small, "bound_frac": str(val), "bound_float": round(float(val), 6)}

    summary["survivors"] = {
        "A6": {"total_subgroups": total_sub_A6, "proper_indices": indices_A6, "sigma_phi4": "77/80"},
        "PSL(3,4)": {"2_4_A5_indices_lt16": sorted(possible_indices_lt16), "sigma_phi12": str(prod_34), "sigma_phi12_float": round(float(prod_34), 6)},
        "PSL(11..14,2)": psl2n_summary,
    }
    summary["sporadics_and_tits"] = sporadic_summary
    summary["status"] = "PASS"
    summary["failures"] = 0

    out_json = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verification_summary.json")
    with open(out_json, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2, sort_keys=True)
    print(f"\nAll numerical checks passed. Summary written to {out_json}")


if __name__ == "__main__":
    main()
