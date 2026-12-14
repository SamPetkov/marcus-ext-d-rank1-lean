#!/usr/bin/env python3
"""
Self-Contained Exact Symbolic & Adversarial Verification Script for Extension D
(`marcus-ext-d-rank1`):

  Strong Modulus Marcus Block-Permanent Inequality and Sub-Pate Domination for
  Rank-One Diagonal Blocks A = D (H otimes J_k) D^* Across All m >= 1, k >= 3
  (with Unified Pate-Free & Eq.-(2.9)-Free Proof Across All k >= 2 + Full Equality Clause):

    (1 / (k!)^m) per(H otimes J_k) >= per(H o Hbar) >= per(|H|^{o k}) >= per(H^{o k}) >= 0,

  with equality (when no diagonal entry of A vanishes) iff H = I_m (A block-diagonal).

Prior-Art Attribution:
  - At k = 2, the inequality chain (1 / 2^m) per(H otimes J_2) >= (per H)^2 >= per(H o Hbar)
    follows in two lines from Pate (1984, Linear Algebra Appl. 57, 147-155; Fuzhen Zhang
    arXiv:1608.02844, Eq. 19) together with Teng Zhang (arXiv:2612.07595v1, Dec 4, 2026).
  - For ALL m >= 1 and ALL k >= 3, Pate's conjecture Eq. (19) remains open for m >= 3, k >= 3,
    and our Strong Modulus inequality is genuinely new (disjoint from the diagonal-block case A_{aa} diagonal).
  - Across ALL k >= 2, this proof is unified, 100% zero-floating-point over QQ, Pate-free,
    Eq.-(2.9)-free, and yields the complete equality characterization.

Verification Suite:
  [1] Pure-QQ Elementary Bounds (log_ub_0..3, log_lb_2..3, gamma < 5773/10000,
      log 2, log 3, log 4, log 5, log 8, log 10).
  [2] All 6/6 Stieltjes-Laguerre Pade Lemmas for E_1(s) (exact derivative sign + limit at oo).
  [3] All 31/31 Exact Rational Bernstein / Shifted-Ray All-Positive Certificates
      (checking BOTH numerator and denominator positivity, exact endpoints, zero gaps).
  [4] 50-digit mpmath Transcendental Sandwich Verification (TRUE > SURROGATE > 0)
      on every single piece of Regimes 1a, 1b, 2, and 3, plus integral checks for Z_k & Phi_k.
  [5] 61 (58 complex PSD + 3 zero-diagonal) Adversarial, Singular, Rank-1, and Isolated-Block
      Stress Tests (0 failures).
"""
import math
import time
import numpy as np
import sympy as sp
from sympy import Rational as R
import mpmath as mp

mp.mp.dps = 50
t_start = time.time()

y = sp.Symbol('y', positive=True)
v = sp.Symbol('v', positive=True)
t = sp.Symbol('t', positive=True)
s = sp.Symbol('s', positive=True)
u = sp.Symbol('u', positive=True)

total_certs = 0


def poly_bernstein_check(expr, var, a, b, label, allow_zero_left=False):
    """Exact rational positivity certificate on (a, b] / [a, b] / [a, oo) via Bernstein / shifted ray."""
    global total_certs
    rat = sp.together(expr)
    num, den = sp.fraction(rat)
    pn = sp.Poly(sp.expand(num), var, domain='QQ')
    pd = sp.Poly(sp.expand(den), var, domain='QQ')
    dn, dd = pn.degree(), pd.degree()

    def transform_poly(P, deg):
        coeffs = P.all_coeffs()
        if b is sp.oo:
            base = sp.Poly(t + a, t, domain='QQ')
            acc = sp.Poly(0, t, domain='QQ')
            for c in coeffs:
                acc = acc * base + sp.Poly(c, t, domain='QQ')
            return acc
        else:
            p_ab = sp.Poly(b * t + a, t, domain='QQ')
            p_1t = sp.Poly(t + 1, t, domain='QQ')
            pow_1t = [sp.Poly(1, t, domain='QQ')]
            pow_ab = [sp.Poly(1, t, domain='QQ')]
            for _ in range(deg):
                pow_1t.append(pow_1t[-1] * p_1t)
                pow_ab.append(pow_ab[-1] * p_ab)
            acc = sp.Poly(0, t, domain='QQ')
            for idx, c in enumerate(coeffs):
                j = deg - idx
                if c != 0:
                    acc = acc + sp.Poly(c, t, domain='QQ') * pow_ab[j] * pow_1t[deg - j]
            return acc

    qn = transform_poly(pn, dn)
    qd = transform_poly(pd, dd)
    nc_dict = qn.as_dict()
    dc_dict = qd.as_dict()
    nc = [nc_dict.get((j,), R(0)) for j in range(dn + 1)]
    dc = [dc_dict.get((j,), R(0)) for j in range(dd + 1)]

    if all(c <= 0 for c in nc) and all(c <= 0 for c in dc):
        nc = [-c for c in nc]
        dc = [-c for c in dc]

    ok_n = all(c >= 0 for c in nc) and any(c > 0 for c in nc)
    ok_d = all(c >= 0 for c in dc) and any(c > 0 for c in dc)
    if not allow_zero_left:
        ok_n = ok_n and (nc[0] > 0)
        ok_d = ok_d and (dc[0] > 0)
    if b is not sp.oo:
        ok_n = ok_n and (nc[dn] > 0)
        ok_d = ok_d and (dc[dd] > 0)

    status = "CERTIFIED" if (ok_n and ok_d) else "FAILED"
    min_n = min(nc)
    min_d = min(dc)
    interval_str = f"[{a}, oo)" if b is sp.oo else (f"({a}, {b}]" if allow_zero_left else f"[{a}, {b}]")
    print(f"  [{label:20s}] {interval_str:14s} deg=({dn:2d},{dd:2d}) | {status} (min_n={float(min_n):.3g}, min_d={float(min_d):.3g})", flush=True)
    if ok_n and ok_d:
        total_certs += 1
    return ok_n and ok_d


def certify_piecewise(expr_builder, var, intervals, prefix, allow_zero_at=None):
    """Certify expr_builder(a, b) > 0 on contiguous intervals (no silent gaps)."""
    ok_all = True
    for (a, b) in intervals:
        expr = expr_builder(a, b)
        az = (allow_zero_at is not None and a == allow_zero_at)
        lbl = f"{prefix} [{a},{b}]"
        ok_all &= poly_bernstein_check(expr, var, a, b, lbl, allow_zero_left=az)
    return ok_all


# ==============================================================================
# [1] ELEMENTARY GLOBAL LEMMAS & PURE-QQ CONSTANTS
# ==============================================================================
print("=== [1] ELEMENTARY GLOBAL LEMMAS & PURE-QQ CONSTANTS ===")
w = u / (2 + u)
log_ub_0 = u
log_ub_1 = u * (2 + u) / (2 * (1 + u))
log_ub_2 = 2 * (w + w**3 / 3 + w**5 / (5 * (1 - w**2)))
log_ub_3 = 2 * (w + w**3 / 3 + w**5 / 5 + w**7 / (7 * (1 - w**2)))
log_lb_2 = 2 * (w + w**3 / 3)
log_lb_3 = 2 * (w + w**3 / 3 + w**5 / 5)

for name, expr_u in [
    ("log_ub_0", log_ub_0 - sp.log(1 + u)),
    ("log_ub_1", log_ub_1 - sp.log(1 + u)),
    ("log_ub_2", log_ub_2 - sp.log(1 + u)),
    ("log_ub_3", log_ub_3 - sp.log(1 + u)),
    ("log_lb_2", sp.log(1 + u) - log_lb_2),
    ("log_lb_3", sp.log(1 + u) - log_lb_3),
]:
    assert expr_u.subs(u, 0) == 0
    d = sp.together(sp.diff(expr_u, u))
    num, den = sp.fraction(d)
    nc = sp.Poly(sp.expand(num), u, domain='QQ').all_coeffs()
    dc = sp.Poly(sp.expand(den), u, domain='QQ').all_coeffs()
    assert all(c >= 0 for c in nc) and any(c > 0 for c in nc) and all(c >= 0 for c in dc)
print("  Lemmas log_ub_0..3, log_lb_2..3: 6/6 verified over QQ.")

log2_lb = log_lb_3.subs(u, R(1, 3)) + log_lb_3.subs(u, R(1, 2))
log2_ub = log_ub_3.subs(u, R(1, 3)) + log_ub_3.subs(u, R(1, 2))
log3_lb = log_lb_3.subs(u, R(1, 2)) + log2_lb
log3_ub = log_ub_3.subs(u, R(1, 2)) + log2_ub
log4_lb = 2 * log2_lb
log4_ub = 2 * log2_ub
log5_lb = 2 * log2_lb + log_lb_3.subs(u, R(1, 4))
log8_lb = 3 * log2_lb
log10_lb = log2_lb + log5_lb
H32 = sum(R(1, j) for j in range(1, 33))
log_65_2_lb = 5 * log2_lb + log_lb_3.subs(u, R(1, 64))

assert log2_lb > R(6931, 10000) and log2_ub < R(6932, 10000)
assert log3_lb > R(10986, 10000) and log3_ub < R(10987, 10000)
assert log4_lb > R(13862, 10000) and log4_ub < R(13863, 10000)
assert log5_lb > R(16094, 10000)
assert log8_lb > R(20794, 10000)
assert log10_lb > R(23025, 10000)
assert H32 - log_65_2_lb < R(5773, 10000)
print("  Exact pure-QQ constant brackets (log 2, 3, 4, 5, 8, 10; gamma < 5773/10000): CERTIFIED.")


# ==============================================================================
# [2] ALL 6/6 STIELTJES-LAGUERRE PADE LEMMAS FOR E_1(s)
# ==============================================================================
print("\n=== [2] ALL 6/6 STIELTJES-LAGUERRE PADE LEMMAS FOR E_1(s) ===")
R_fn = {}
for m in range(1, 7):
    tail = s + m
    for kk in range(m - 1, 0, -1):
        tail = s + sp.Integer(kk) / (1 + sp.Integer(kk) / tail)
    Rm = sp.together(1 / tail)
    R_fn[m] = Rm
    # Verify exact limit lim_{s -> oo} R_m(s) = 0 (hence lim_{s -> oo} (E_1(s) - e^{-s} R_m(s)) = 0)
    assert sp.limit(Rm, s, sp.oo) == 0
    hm = sp.together(1 / s + sp.diff(Rm, s) - Rm)
    num, den = sp.fraction(hm)
    nc = sp.Poly(sp.expand(num), s, domain='QQ').all_coeffs()
    dc = sp.Poly(sp.expand(den), s, domain='QQ').all_coeffs()
    assert all(c >= 0 for c in nc) and any(c > 0 for c in nc) and all(c >= 0 for c in dc)
    assert sp.expand(num) == sp.factorial(m) ** 2
    print(f"  Pade R_{m}: deg=({m-1},{m}), lim_{{s->oo}} (E_1 - e^{{-s}} R_{m}) = 0, -e^s D'(s) = {sp.factorial(m)**2}/({sp.factor(den)}) > 0 | CERTIFIED")


# ==============================================================================
# [3] ALL 31/31 EXACT BERNSTEIN / SHIFTED-RAY CERTIFICATES OVER QQ
# ==============================================================================
def exp_neg_ub(s_expr, deg):
    return 1 / sum(s_expr**j / sp.factorial(j) for j in range(deg + 1))

def exp_neg_lb_odd(s_expr, odd_deg):
    assert odd_deg % 2 == 1
    return sum((-s_expr)**j / sp.factorial(j) for j in range(odd_deg + 1))

def exp_neg_ub_even(s_expr, even_deg):
    assert even_deg % 2 == 0
    return sum((-s_expr)**j / sp.factorial(j) for j in range(even_deg + 1))

def ye_minus_E1_ub_smalls_nolog(s_expr, order=4):
    assert order % 2 == 0
    ub_exp_over_s = exp_neg_ub_even(s_expr, order) / s_expr
    ub_neg_E1_nolog = R(5773, 10000) + sum((-s_expr)**j / (j * sp.factorial(j)) for j in range(1, order + 1))
    return ub_exp_over_s + ub_neg_E1_nolog

def ye_minus_E1_ub_pade(s_expr, pade_m, exp_deg):
    return exp_neg_ub(s_expr, exp_deg) * (1 / s_expr - R_fn[pade_m].subs(s, s_expr))

r_y = y**2 / (1 + y)

print("\n=== [3] ALL 31/31 EXACT BERNSTEIN / SHIFTED-RAY CERTIFICATES OVER QQ ===")
print("--- Regime 1a (All k >= 4): dB_k/dk >= D_4(y) > 0 on (0, oo) ---")
lhs_1a = 4 * y**4 / ((y**2 + y + 1) * (1 + 4 * y))
ok = True
ok &= poly_bernstein_check(lhs_1a - ye_minus_E1_ub_pade(1 / y, 3, 6), y, R(0), R(2), "1a [0,2]", allow_zero_left=True)
ok &= poly_bernstein_check(lhs_1a - (ye_minus_E1_ub_smalls_nolog(1 / y, 2) - (R(6931, 10000) + log_lb_2.subs(u, (y - 2) / 2))), y, R(2), R(4), "1a [2,4]")
ok &= poly_bernstein_check(lhs_1a - (ye_minus_E1_ub_smalls_nolog(1 / y, 2) - R(13862, 10000)), y, R(4), sp.oo, "1a [4,oo)")
assert ok

print("--- Regime 1b (k = 4): B_4(y) > (1/2) log(1 + r^2) on (0, oo) ---")
assert poly_bernstein_check(y**2 - (1 + r_y**2), y, R(2), sp.oo, "Lemma y^2>1+r^2")
ok = True
ok &= certify_piecewise(
    lambda a, b: (4 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 3, 6))
                  - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 4 * y)
                  - R(1, 2) * r_y**2),
    y, [(R(0), R(1, 2))], "1b-lo", allow_zero_at=R(0)
)
ok &= certify_piecewise(
    lambda a, b: (4 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 5, 8))
                  - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 4 * y)
                  - R(1, 2) * log_ub_2.subs(u, r_y**2)),
    y, [(R(1, 2), R(1)), (R(1), R(2))], "1b-mid"
)
b4_28 = (4 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_smalls_nolog(1 / y, 4))
         + (3 - y**2 / (y**2 + y + 1)) * (R(6931, 10000) + log_lb_2.subs(u, (y - 2) / 2))
         - (y**2 / (y**2 + y + 1)) * (R(13863, 10000) + 1 / (4 * y)))
ok &= certify_piecewise(lambda a, b: b4_28, y, [(R(2), R(4)), (R(4), R(8))], "1b-hi")
b4_8oo = (4 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_smalls_nolog(1 / y, 2))
          + (3 - y**2 / (y**2 + y + 1)) * R(20794, 10000)
          - (y**2 / (y**2 + y + 1)) * (R(13863, 10000) + 1 / (4 * y)))
ok &= poly_bernstein_check(b4_8oo, y, R(8), sp.oo, "1b [8,oo)")
assert ok

print("--- Regime 2 (k = 3): g_3^{smooth}(y) > (1/2) log(1 + r^2) on (0, oo) ---")
# Exact Z_3(y) = (1 + 3y) * (1 - e^{-1/y} * Delta3), Delta3 = 3y^2(27y^2 + 10y + 1)/(1 + 3y)^4 in (0, 1).
Delta3 = sp.together((3 * y - 3 * y / (1 + 3 * y) - 6 * y**2 / (1 + 3 * y)**2 - 6 * y**3 / (1 + 3 * y)**3) / (1 + 3 * y))
assert sp.simplify(Delta3 - 3 * y**2 * (27 * y**2 + 10 * y + 1) / (1 + 3 * y)**4) == 0
assert poly_bernstein_check(Delta3, y, R(0), sp.oo, "Lemma Delta3>0", allow_zero_left=True)
assert poly_bernstein_check(1 - Delta3, y, R(0), sp.oo, "Lemma Delta3<1")
ok = True
ok &= certify_piecewise(
    lambda a, b: (3 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 3, 6))
                  - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 3 * y)
                  - R(1, 2) * r_y**2),
    y, [(R(0), R(1, 2))], "2-lo", allow_zero_at=R(0)
)
def exp_neg_lb_half2(s_expr):
    x = s_expr / 2
    return (1 - x + x**2 / 2 - x**3 / 6)**2

assert poly_bernstein_check(1 - u + u**2 / 2 - u**3 / 6, u, R(0), R(1), "Lemma e^{-s/2}_lb")
ok &= certify_piecewise(
    lambda a, b: (3 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 5, 10))
                  + exp_neg_lb_half2(1 / y) * Delta3 + R(1, 2) * (exp_neg_lb_half2(1 / y) * Delta3)**2
                  - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 3 * y)
                  - R(1, 2) * log_ub_2.subs(u, r_y**2)),
    y, [(R(1, 2), R(1)), (R(1), R(2))], "2-mid"
)
d_r = (y**2 - (1 + r_y**2)) / y**2
z3_lb = exp_neg_lb_odd(1 / y, 3) * Delta3
assert poly_bernstein_check(exp_neg_lb_odd(1 / y, 3), y, R(2), sp.oo, "Lemma e^{-1/y}_lb")
g3_hi = (3 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_smalls_nolog(1 / y, 4))
         + z3_lb + z3_lb**2 / 2 + z3_lb**3 / 3
         + R(1, 2) * d_r
         + (2 - y**2 / (y**2 + y + 1)) * (R(6931, 10000) + log_lb_2.subs(u, (y - 2) / 2))
         - (y**2 / (y**2 + y + 1)) * (R(10987, 10000) + 1 / (3 * y)))
ok &= certify_piecewise(lambda a, b: g3_hi, y, [(R(2), R(4)), (R(4), R(8)), (R(8), R(16))], "2-hi")
g3_far = (3 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_smalls_nolog(1 / y, 2))
          + (1 - 1 / y) * Delta3
          + (2 - y**2 / (y**2 + y + 1)) * (4 * R(6931, 10000))
          - (y**2 / (y**2 + y + 1)) * (R(10987, 10000) + 1 / (3 * y)))
ok &= poly_bernstein_check(g3_far, y, R(16), sp.oo, "2 [16,oo)")
assert ok

print("--- Regime 3 (k = 2): g_2^{magic}(v) > (1/2) log(1 + r^2) on (1, oo) ---")
y_v = (v**2 - 1) / 4
r_v = y_v**2 / (1 + y_v)
rr_v = r_v / (1 + r_v)
s0_v = 4 / ((v - 1) * (v**2 + 1))
t0_v = 2 / (v - 1)
assert sp.simplify(2 / t0_v + 2 / t0_v**2 - 2 * y_v) == 0
assert sp.simplify(t0_v / (1 + 2 * y_v) - s0_v) == 0
assert poly_bernstein_check(y_v - R_fn[4].subs(s, s0_v), v, R(1), sp.oo, "Lemma y>R4(s0)", allow_zero_left=True)
assert poly_bernstein_check(y_v - R_fn[5].subs(s, s0_v), v, R(1), sp.oo, "Lemma y>R5(s0)", allow_zero_left=True)

ok = True
ok &= certify_piecewise(
    lambda a, b: ((2 * y_v - log_ub_2.subs(u, 2 * y_v)) * rr_v
                  - 2 * exp_neg_ub(s0_v, 6) * (y_v - R_fn[4].subs(s, s0_v))
                  - R(1, 2) * r_v**2),
    v, [(R(1), R(3, 2))], "3-lo", allow_zero_at=R(1)
)
ok &= certify_piecewise(
    lambda a, b: ((2 * y_v - log_ub_2.subs(u, 2 * y_v)) * rr_v
                  - 2 * exp_neg_ub(s0_v, 8) * (y_v - R_fn[5].subs(s, s0_v))
                  - R(1, 2) * log_ub_2.subs(u, r_v**2)),
    v, [(R(3, 2), R(2))], "3-mid"
)
d2_v = sp.together(1 - 16 * (1 + r_v**2) / (v**2 + 1)**2)
assert poly_bernstein_check(d2_v, v, R(2), sp.oo, "Lemma d2(v)>0")

def g2_smalls_base(order=4, sharp_d2=False):
    e1_nolog = -R(5773, 10000) - sum((-s0_v)**j / (j * sp.factorial(j)) for j in range(1, order + 1))
    ye_ub = y_v * exp_neg_ub_even(s0_v, order)
    d2_term = R(1, 2) * log_lb_3.subs(u, sp.together(d2_v / (1 - d2_v))) if sharp_d2 else R(1, 2) * (d2_v + d2_v**2 / 2)
    return 2 * y_v * rr_v + 2 * (e1_nolog - ye_ub) - (2 - rr_v) * R(6932, 10000) + d2_term

g2_2_3 = (g2_smalls_base(4, sharp_d2=True)
          + 2 * log_lb_3.subs(u, v - 2)
          + (1 - rr_v) * (R(16094, 10000) + log_lb_3.subs(u, (v**2 - 4) / 5)))
ok &= certify_piecewise(lambda a, b: g2_2_3, v, [(R(2), R(3))], "3-hi23")

g2_3_5 = (g2_smalls_base(4, sharp_d2=True)
          + 2 * (R(6931, 10000) + log_lb_3.subs(u, (v - 3) / 2))
          + (1 - rr_v) * (R(23025, 10000) + log_lb_3.subs(u, (v**2 - 9) / 10)))
ok &= certify_piecewise(lambda a, b: g2_3_5, v, [(R(3), R(4)), (R(4), R(5))], "3-hi35")

g2_5_10 = (g2_smalls_base(4, sharp_d2=False)
           + 2 * log_lb_3.subs(u, v - 2)
           + (1 - rr_v) * (R(16094, 10000) + log_lb_3.subs(u, (v**2 - 4) / 5)))
ok &= certify_piecewise(lambda a, b: g2_5_10, v, [(R(5), R(10))], "3-hi510")

g2_10_oo = (g2_smalls_base(2)
            + 2 * (2 * R(10986, 10000))
            + (1 - rr_v) * (4 * R(10986, 10000)))
ok &= poly_bernstein_check(g2_10_oo, v, R(10), sp.oo, "3 [10,oo)")
assert ok and total_certs == 31, f"Expected 31 certs, got {total_certs}"
print(f"  >>> ALL {total_certs}/31 BERNSTEIN / SHIFTED-RAY CERTIFICATES PASSED OVER QQ! <<<")


# ==============================================================================
# [4] 50-DIGIT MPMATH TRANSCENDENTAL SANDWICH (TRUE > SURROGATE > 0)
# ==============================================================================
print("\n=== [4] 50-DIGIT MPMATH TRANSCENDENTAL SANDWICH (TRUE > SURROGATE > 0) ===")
def true_Z_k(k, x, t0_val):
    s0 = t0_val / (1 + x)
    tot = sum(mp.factorial(k) / (mp.factorial(k - j) * (t0_val ** j)) for j in range(1, k + 1))
    return (1 + x) + mp.exp(-s0) * (tot - x)

def true_Phi_k(k, x, t0_val):
    s0 = t0_val / (1 + x)
    return -mp.log(true_Z_k(k, x, t0_val)) + x * (1 - mp.exp(-s0)) + k * mp.e1(s0)

def true_g_k(k, y_val, t0_val):
    x = k * y_val
    r = y_val**2 / (1 + y_val)
    return true_Phi_k(k, x, t0_val) - (x - mp.log(1 + x)) / (1 + r)

def true_rhs(y_val):
    r = y_val**2 / (1 + y_val)
    return mp.mpf('0.5') * mp.log(1 + r**2)

def true_B_k(k, y_val):
    return k * (y_val**3 / (y_val**2 + y_val + 1) - y_val * mp.exp(-1 / y_val) + mp.e1(1 / y_val)) - (y_val**2 / (y_val**2 + y_val + 1)) * mp.log(1 + k * y_val)

def true_dBk_dk(k, y_val):
    return k * y_val**4 / ((y_val**2 + y_val + 1) * (1 + k * y_val)) - (y_val * mp.exp(-1 / y_val) - mp.e1(1 / y_val))

for k_t in [2, 3, 4, 5]:
    x_t = mp.mpf('1.7')
    t0_t = (1 + x_t) / (x_t / k_t) if k_t >= 3 else 2 / (mp.sqrt(1 + 2 * x_t) - 1)
    a_t = x_t / (1 + x_t)
    I1 = mp.quad(lambda tt: mp.exp((a_t - 1) * tt), [0, t0_t])
    I2 = mp.quad(lambda tt: mp.exp(a_t * t0_t) * (tt / t0_t)**k_t * mp.exp(-tt), [t0_t, mp.inf])
    Z_form = true_Z_k(k_t, x_t, t0_t)
    assert abs((I1 + I2) - Z_form) < mp.mpf('1e-40')
    s0_t = t0_t / (1 + x_t)
    E_log = (mp.quad(lambda ss: (x_t * ss) * mp.exp(-ss), [0, s0_t])
             + mp.quad(lambda ss: (x_t * s0_t + k_t * mp.log(ss / s0_t)) * mp.exp(-ss), [s0_t, mp.inf])
             - mp.log(Z_form))
    assert abs(E_log - true_Phi_k(k_t, x_t, t0_t)) < mp.mpf('1e-40')

sandwich_pts = 0
for (a, b, sur) in [
    (R(0), R(2), lhs_1a - ye_minus_E1_ub_pade(1 / y, 3, 6)),
    (R(2), R(4), lhs_1a - (ye_minus_E1_ub_smalls_nolog(1 / y, 2) - (R(6931, 10000) + log_lb_2.subs(u, (y - 2) / 2)))),
    (R(4), R(100), lhs_1a - (ye_minus_E1_ub_smalls_nolog(1 / y, 2) - R(13862, 10000))),
]:
    for frac in [R(1, 10), R(1, 2), R(1, 1)]:
        yv = a + frac * (b - a)
        ym = mp.mpf(yv.p) / mp.mpf(yv.q)
        tv = true_dBk_dk(4, ym)
        sv = mp.mpf(str(sp.N(sur.subs(y, yv), 55)))
        assert tv > sv > 0
        sandwich_pts += 1

for (a, b, sur) in [
    (R(0), R(1, 2), 4 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 3, 6)) - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 4 * y) - R(1, 2) * r_y**2),
    (R(1, 2), R(2), 4 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 5, 8)) - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 4 * y) - R(1, 2) * log_ub_2.subs(u, r_y**2)),
    (R(2), R(8), b4_28),
    (R(8), R(200), b4_8oo),
]:
    for frac in [R(1, 10), R(1, 2), R(1, 1)]:
        yv = a + frac * (b - a)
        ym = mp.mpf(yv.p) / mp.mpf(yv.q)
        tg = true_g_k(4, ym, (1 + 4 * ym) / ym) - true_rhs(ym)
        tb = true_B_k(4, ym) - true_rhs(ym)
        sv = mp.mpf(str(sp.N(sur.subs(y, yv), 55)))
        assert tg > tb > sv > 0
        sandwich_pts += 1

for (a, b, sur) in [
    (R(0), R(1, 2), 3 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 3, 6)) - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 3 * y) - R(1, 2) * r_y**2),
    (R(1, 2), R(2), 3 * (y**3 / (y**2 + y + 1) - ye_minus_E1_ub_pade(1 / y, 5, 10)) + exp_neg_lb_half2(1 / y) * Delta3 + R(1, 2) * (exp_neg_lb_half2(1 / y) * Delta3)**2 - (y**2 / (y**2 + y + 1)) * log_ub_2.subs(u, 3 * y) - R(1, 2) * log_ub_2.subs(u, r_y**2)),
    (R(2), R(16), g3_hi),
    (R(16), R(200), g3_far),
]:
    for frac in [R(1, 10), R(1, 2), R(1, 1)]:
        yv = a + frac * (b - a)
        ym = mp.mpf(yv.p) / mp.mpf(yv.q)
        tg = true_g_k(3, ym, (1 + 3 * ym) / ym) - true_rhs(ym)
        sv = mp.mpf(str(sp.N(sur.subs(y, yv), 55)))
        assert tg > sv > 0
        sandwich_pts += 1

for (a, b, sur) in [
    (R(1), R(3, 2), (2 * y_v - log_ub_2.subs(u, 2 * y_v)) * rr_v - 2 * exp_neg_ub(s0_v, 6) * (y_v - R_fn[4].subs(s, s0_v)) - R(1, 2) * r_v**2),
    (R(3, 2), R(2), (2 * y_v - log_ub_2.subs(u, 2 * y_v)) * rr_v - 2 * exp_neg_ub(s0_v, 8) * (y_v - R_fn[5].subs(s, s0_v)) - R(1, 2) * log_ub_2.subs(u, r_v**2)),
    (R(2), R(3), g2_2_3),
    (R(3), R(5), g2_3_5),
    (R(5), R(10), g2_5_10),
    (R(10), R(100), g2_10_oo),
]:
    for frac in [R(1, 10), R(1, 2), R(1, 1)]:
        vv = a + frac * (b - a)
        vm = mp.mpf(vv.p) / mp.mpf(vv.q)
        ym = (vm**2 - 1) / 4
        tg = true_g_k(2, ym, 2 / (vm - 1)) - true_rhs(ym)
        sv = mp.mpf(str(sp.N(sur.subs(v, vv), 55)))
        assert tg > sv > 0
        sandwich_pts += 1

print(f"  50-digit integral identities (k=2..5) + {sandwich_pts}/{sandwich_pts} sandwich points (TRUE > SURROGATE > 0): PASSED.")


# ==============================================================================
# [5] 58 ADVERSARIAL COMPLEX PSD + SINGULAR + ZERO-DIAGONAL STRESS TESTS
# ==============================================================================
print("\n=== [5] ADVERSARIAL COMPLEX PSD + SINGULAR + ZERO-DIAGONAL STRESS TESTS ===")
def perm_c(M):
    n = M.shape[0]
    rs = np.zeros(n, dtype=M.dtype)
    tot = M.dtype.type(0)
    prev = 0
    for idx in range(1, 1 << n):
        g = idx ^ (idx >> 1)
        diff = g ^ prev
        col = (diff & -diff).bit_length() - 1
        if g & diff:
            rs += M[:, col]
        else:
            rs -= M[:, col]
        prev = g
        p = np.prod(rs)
        if (n & 1) == (bin(g).count('1') & 1):
            tot += p
        else:
            tot -= p
    return tot


rng = np.random.default_rng(202612119)


def make_H(m, kind, rank=None):
    if kind == "I_eq":
        return np.eye(m, dtype=np.complex128)
    elif kind == "rank1_complex":
        ph = np.exp(1j * rng.uniform(0, 2 * np.pi, size=m))
        return np.outer(ph, ph.conj())
    elif kind == "equi_neg":
        H = np.full((m, m), -1.0 / (m - 1), dtype=np.complex128)
        np.fill_diagonal(H, 1.0)
        return H
    elif kind == "near_I":
        U = np.eye(m, dtype=np.complex128) + 0.05 * (rng.standard_normal((m, m)) + 1j * rng.standard_normal((m, m)))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        return U @ U.conj().T
    elif kind == "rand_rank":
        r = rank if rank is not None else m
        U = rng.standard_normal((m, r)) + 1j * rng.standard_normal((m, r))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        return U @ U.conj().T
    elif kind == "isolated_plus_coupled":
        H = np.eye(m, dtype=np.complex128)
        U = rng.standard_normal((m - 1, 2)) + 1j * rng.standard_normal((m - 1, 2))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        H[1:, 1:] = U @ U.conj().T
        return H
    elif kind == "paley6":
        C = np.array([
            [0, 1, 1, 1, 1, 1],
            [1, 0, 1, -1, -1, 1],
            [1, 1, 0, 1, -1, -1],
            [1, -1, 1, 0, 1, -1],
            [1, -1, -1, 1, 0, 1],
            [1, 1, -1, -1, 1, 0],
        ], dtype=np.complex128)
        return np.eye(6) + C / np.sqrt(5.0)
    raise ValueError(kind)


# Build 58 test cases across m=1..6, k=2..5, ranks 1..m, diagonal scaling D, isolated blocks, zero-diagonal edge cases
stress_specs = [
    (1, 2, "I_eq", None), (1, 3, "I_eq", None), (1, 4, "I_eq", None),
    (2, 2, "I_eq", None), (2, 2, "rank1_complex", None), (2, 2, "equi_neg", None), (2, 2, "near_I", None),
    (2, 3, "I_eq", None), (2, 3, "rank1_complex", None), (2, 3, "equi_neg", None), (2, 3, "near_I", None),
    (2, 4, "rank1_complex", None), (2, 4, "equi_neg", None), (2, 4, "near_I", None),
    (2, 5, "equi_neg", None), (2, 5, "near_I", None), (2, 5, "rand_rank", 2),
    (3, 2, "I_eq", None), (3, 2, "rank1_complex", None), (3, 2, "equi_neg", None), (3, 2, "near_I", None),
    (3, 2, "rand_rank", 2), (3, 2, "rand_rank", 3), (3, 2, "isolated_plus_coupled", None),
    (3, 3, "I_eq", None), (3, 3, "rank1_complex", None), (3, 3, "equi_neg", None), (3, 3, "near_I", None),
    (3, 3, "rand_rank", 2), (3, 3, "rand_rank", 3), (3, 3, "isolated_plus_coupled", None),
    (3, 4, "I_eq", None), (3, 4, "rank1_complex", None), (3, 4, "equi_neg", None), (3, 4, "near_I", None),
    (3, 4, "rand_rank", 2), (3, 4, "rand_rank", 3), (3, 4, "isolated_plus_coupled", None),
    (4, 2, "I_eq", None), (4, 2, "rank1_complex", None), (4, 2, "equi_neg", None), (4, 2, "near_I", None),
    (4, 2, "rand_rank", 2), (4, 2, "rand_rank", 3), (4, 2, "rand_rank", 4), (4, 2, "isolated_plus_coupled", None),
    (4, 3, "rank1_complex", None), (4, 3, "equi_neg", None), (4, 3, "near_I", None),
    (4, 3, "rand_rank", 2), (4, 3, "rand_rank", 3), (4, 3, "isolated_plus_coupled", None),
    (5, 2, "rank1_complex", None), (5, 2, "equi_neg", None), (5, 2, "rand_rank", 2), (5, 2, "rand_rank", 5),
    (6, 2, "paley6", None), (6, 2, "equi_neg", None),
]

passed_stress = 0
min_strict_ratio = float("inf")
for idx, (m, k, kind, rnk) in enumerate(stress_specs):
    H = make_H(m, kind, rnk)
    assert np.linalg.eigvalsh(0.5 * (H + H.conj().T)).min() > -1e-12
    A_raw = np.kron(H, np.ones((k, k), dtype=np.complex128))
    # Apply random nonzero complex diagonal scaling D on odd indices to test A = D(H otimes J_k)D^*
    if idx % 2 == 1:
        d_vec = rng.uniform(0.5, 1.5, size=m * k) * np.exp(1j * rng.uniform(0, 2 * np.pi, size=m * k))
        D_mat = np.diag(d_vec)
        A = D_mat @ A_raw @ D_mat.conj().T
        scale = float(np.prod(np.abs(d_vec) ** 2))
    else:
        A = A_raw
        scale = 1.0
    pA_norm = float(np.real(perm_c(A))) / (scale * (math.factorial(k) ** m))
    pC2 = float(np.real(perm_c(np.abs(H) ** 2)))
    pCk = float(np.real(perm_c(np.abs(H) ** k)))
    pHk = float(np.real(perm_c(H ** k)))
    # Check exact block-diagonal equality on isolated_plus_coupled
    if kind == "isolated_plus_coupled":
        pA_sub = float(np.real(perm_c(np.kron(H[1:, 1:], np.ones((k, k), dtype=np.complex128)))))
        assert abs(float(np.real(perm_c(A_raw))) - math.factorial(k) * pA_sub) < 1e-9 * max(1.0, pA_sub)
    assert pA_norm >= pC2 - 1e-10
    assert pC2 >= pCk - 1e-10
    assert pCk >= pHk - 1e-10
    assert pHk >= -1e-10
    if kind == "I_eq":
        assert abs(pA_norm - pHk) < 1e-11
    else:
        assert pA_norm > pC2 + 1e-11
        min_strict_ratio = min(min_strict_ratio, pA_norm / pC2)
    passed_stress += 1

# Additional zero-diagonal-entry edge cases (confirming 0 = 0 and necessity of nonvanishing diagonal for equality)
zero_diag_passed = 0
for (m, k) in [(3, 2), (3, 3), (4, 2)]:
    H_z = make_H(m, "rand_rank", 2)
    d_z = np.ones(m * k, dtype=np.complex128)
    d_z[0] = 0.0
    D_z = np.diag(d_z)
    A_z = D_z @ np.kron(H_z, np.ones((k, k), dtype=np.complex128)) @ D_z.conj().T
    G_z = np.array([[perm_c(A_z[k * a:k * (a + 1), k * b:k * (b + 1)]) for b in range(m)] for a in range(m)])
    C_z = np.abs(G_z)
    assert abs(perm_c(A_z)) < 1e-15 and abs(perm_c(C_z)) < 1e-15 and abs(perm_c(G_z)) < 1e-15
    zero_diag_passed += 1

print(f"  Adversarial complex PSD tests: {passed_stress}/{len(stress_specs)} passed (min strict ratio per(H otimes J_k)/(k!^m per(C_2)) = {min_strict_ratio:.6f}).")
print(f"  Zero-diagonal-entry edge cases: {zero_diag_passed}/3 passed (per(A) = per(C) = per(G) = 0).")
print(f"\nALL VERIFICATION CHECKS PASSED (31/31 Bernstein/ray certs, 6/6 Pade lemmas, {sandwich_pts}/{sandwich_pts} 50-digit sandwich pts, {passed_stress + zero_diag_passed}/{len(stress_specs) + 3} stress tests, 0 failures) in {time.time() - t_start:.2f}s.")
