#!/usr/bin/env python3
"""Zero-float exact-Q and Arb interval verifier for the complete sharp
negative-moment spherical Khinchin inequality in all dimensions d >= 3.

AST discipline: (0, 0, 0) -- zero float literals, zero float() calls,
zero floating-point math/numpy/scipy imports. All transcendental bounds
use rigorous python-flint Arb ball arithmetic (ctx.prec = 256).
"""

import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, ctx, fmpq

ctx.prec = 256

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}


def Q(num: int, den: int = 1) -> arb:
    """Convert an exact rational num/den into an Arb ball."""
    return arb(fmpq(num, den))


def frac_to_arb(fr: Fraction) -> arb:
    """Convert a Python Fraction into an Arb ball."""
    return arb(fmpq(fr.numerator, fr.denominator))


def arb_interval(a: Fraction, b: Fraction) -> arb:
    """Rigorous Arb ball enclosing the closed rational interval [a, b]."""
    assert a <= b
    return frac_to_arb(a).union(frac_to_arb(b))


def arb_str_hi(x: arb, digits: int = 12) -> str:
    """Decimal string representation of an upper bound on x (no floats)."""
    return x.upper().str(digits, radius=False)


def arb_str_lo(x: arb, digits: int = 12) -> str:
    """Decimal string representation of a lower bound on x (no floats)."""
    return x.lower().str(digits, radius=False)


def check_ast_zero_float(path: Path) -> dict:
    """Verify AST (0, 0, 0): no float literals, no float() calls, no float libs."""
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                forbidden_imports += 1
    assert (float_literals, float_calls, forbidden_imports) == (0, 0, 0), (
        f"AST violation: {(float_literals, float_calls, forbidden_imports)}"
    )
    return {
        "float_literals": float_literals,
        "float_calls": float_calls,
        "forbidden_imports": forbidden_imports,
        "tuple": [float_literals, float_calls, forbidden_imports],
    }


def j_nu_normalized(nu: arb, t: arb) -> arb:
    """Normalized spherical Bessel characteristic function j_nu(t) = 2^nu Gamma(nu+1) t^{-nu} J_nu(t)."""
    return (arb(2) ** nu) * (nu + 1).gamma() * (t ** (-nu)) * t.bessel_j(nu)


def psi_inf(d: int, p: arb) -> arb:
    """Gaussian limit Psi_{d,p}(inf) = (1/2) (2d)^{p/2} Gamma(p/2)."""
    return Q(1, 2) * ((arb(2 * d)) ** (p / 2)) * (p / 2).gamma()


def c_inf(d: int, p: arb) -> arb:
    """Gaussian constant C_{d,inf}(p) = (d/2)^{p/2} Gamma((d-p)/2) / Gamma(d/2)."""
    da = arb(d)
    return ((da / 2) ** (p / 2)) * ((da - p) / 2).gamma() / (da / 2).gamma()


def c_two(d: int, p: arb) -> arb:
    """Two-term constant C_{d,2}(p) = 2^{p/2} Gamma(d/2) Gamma(d-p-1) / (Gamma((d-p)/2) Gamma(d-p/2-1))."""
    da = arb(d)
    return (
        (arb(2) ** (p / 2))
        * (da / 2).gamma()
        * (da - p - 1).gamma()
        / (((da - p) / 2).gamma() * (da - p / 2 - 1).gamma())
    )


def holder_thresh_2(p: arb, s0: Fraction) -> arb:
    """Interpolation threshold (s0/2)^{p/2} exp(-p*(s0-2)/4) for [2, s0]."""
    s0a = frac_to_arb(s0)
    return ((s0a / 2) ** (p / 2)) * (-p * (s0a - 2) / 4).exp()


def holder_mid_factor(p: arb, s1: Fraction, s2: Fraction) -> arb:
    """Exact max over s in [s1, s2] of (s / (s1^theta * s2^(1-theta)))^{p/2}."""
    a1 = frac_to_arb(s1)
    a2 = frac_to_arb(s2)
    s_star = (a2 - a1) / (a2 / a1).log()
    theta = (a2 - s_star) / (a2 - a1)
    base = s_star / ((a1 ** theta) * (a2 ** (1 - theta)))
    return base ** (p / 2)


def main_bound_ratio(d: int, p: arb, s: arb) -> arb:
    """Closed-form quadratic-shift Laplace bound exp(-r * g(y)) on Main/Psi_inf."""
    r = p / 2
    w = arb(4) * p / (s * arb(d + 2))
    y = ((arb(1) + w).sqrt() - arb(1)) / 2
    g = (arb(1) + y).log() - y / (arb(2) * (arb(1) + y))
    return (-r * g).exp()


def sturm_t0(d: int) -> tuple[arb, arb, arb]:
    """Return (nu, t1, t0) where t1 = sqrt(nu^2 - 1/4), t0 = t1 + (31/20) t1^(1/3)."""
    nu = Q(d - 2, 2)
    t1 = (nu * nu - Q(1, 4)).sqrt()
    t0 = t1 + Q(31, 20) * (t1 ** Q(1, 3))
    return nu, t1, t0


def sonin_c_const(d: int, t_cut: arb) -> arb:
    """Sonin envelope constant C_Sonin(d, t_cut) for |j_nu(t)| <= C_Sonin * t^{-(d-1)/2}, t >= t_cut."""
    nu = Q(d - 2, 2)
    t1_sq = nu * nu - Q(1, 4)
    return (
        (arb(2) ** nu)
        * (nu + 1).gamma()
        * (arb(2) / arb.pi()).sqrt()
        / (arb(1) - t1_sq / (t_cut * t_cut)).sqrt()
    )


def tail_bound_ratio(d: int, p: arb, s: arb) -> arb:
    """Closed-form Sonin tail bound Tail(d, p, s) / Psi_inf(d, p) from t0 = t1 + (31/20) t1^(1/3).

    Algebraically grouped to avoid interval-dependency blowup:
      rho = C_Sonin(d, t0) * t0^{-(d-1)/2}
      Tail / Psi_inf = 2 * rho^s * ((s * t0^2) / (2d))^{p/2} / ((s*(d-1)/2 - p) * Gamma(p/2))
    """
    _, _, t0 = sturm_t0(d)
    c_son = sonin_c_const(d, t0)
    rho = c_son * (t0 ** Q(-(d - 1), 2))
    denom = s * Q(d - 1, 2) - p
    assert denom > 0
    base_p = s * t0 * t0 / arb(2 * d)
    return arb(2) * (rho ** s) * (base_p ** (p / 2)) / (denom * (p / 2).gamma())


def log_rho_exact(d: int) -> arb:
    """log(C_Sonin(d, t0) / t0^{(d-1)/2})."""
    _, _, t0 = sturm_t0(d)
    c_son = sonin_c_const(d, t0)
    return c_son.log() - Q(d - 1, 2) * t0.log()


def verify_sturm_polynomial() -> dict:
    """Block 2: Exact rational certificate for V_4(z) > 0 on [0, 31/20] and alternating decay."""
    z_max = Fraction(31, 20)
    # Alternating ratio r_2 = 2 * z^3 / 30 < 1 guarantees tail >= 0
    ratio_k2 = Fraction(2, 30) * (z_max ** 3)
    assert ratio_k2 < 1
    # Check V_4(z) = 1 - z^3/3 + z^6/45 - z^9/1620 on [0, z_max]
    # Let u = z^3 in [0, u_max], P(u) = 1 - u/3 + u^2/45 - u^3/1620
    # P'(u) = -1/3 + 2u/45 - u^2/540 = -(180 - 24u + u^2)/540 = -((u-12)^2 + 36)/540 < 0 for ALL u!
    # So P(u) is strictly decreasing everywhere, hence min on [0, u_max] is P(u_max)!
    u_max = z_max ** 3
    p_at_umax = Fraction(1) - u_max / 3 + (u_max ** 2) / 45 - (u_max ** 3) / 1620
    assert p_at_umax > 0
    # Check discriminant of P'(u) numerator u^2 - 24u + 180 = (u-12)^2 + 36 > 0
    assert 24 * 24 - 4 * 1 * 180 == -144 < 0
    return {
        "z_max": str(z_max),
        "ratio_k2_lt_1": str(ratio_k2),
        "V4_at_z_max_exact": str(p_at_umax),
        "V4_at_z_max_approx": arb_str_lo(frac_to_arb(p_at_umax), 10),
        "derivative_discriminant": -144,
    }


def verify_np_base_cases() -> dict:
    """Block 3: Certify NP induction base case for all d >= 6 and d = 5 (projection + NP)."""
    # 1. Exact rational check for d >= 10 monotonicity factor (1 + 2/d)^((d-2)/2) >= (6/5)^4 > 2
    step_d10 = Fraction(6, 5) ** 4
    assert step_d10 == Fraction(1296, 625) and step_d10 > 2

    # 2. Endpoint t = 0 for d = 6, 7, 8, 9 (and d = 10, 11 for base of d -> d+2 induction)
    t0_slacks = {}
    for d in [6, 7, 8, 9, 10, 11]:
        p = arb(d - 4)
        val = c_inf(d, p) * (arb(2) ** (arb(1) - p / 2) - arb(3) ** (-p / 2))
        if d == 6:
            # Exact equality: (3/2) * (1 - 1/3) = 1
            assert (val - 1).contains(0)
            t0_slacks[str(d)] = "0 (exact equality)"
        else:
            assert val > 1
            t0_slacks[str(d)] = arb_str_lo(val - 1, 10)

    # 3. Endpoint t = 0 derivative positivity for d = 6 (p in [2, 4]) and d >= 7
    # d = 6: log(3/2) - (1 - gamma) + (2/7)*log(3/2) > 0
    euler_gamma = -arb(1).digamma()
    d6_deriv_lb = Q(9, 7) * Q(3, 2).log() - (arb(1) - euler_gamma)
    assert d6_deriv_lb > 0
    d7_deriv_lb = Q(7, 4).log() - (arb(1) - euler_gamma)
    assert d7_deriv_lb > 0

    # 4. Endpoint t = 1 for d in {6, ..., 21} across p in [d-4, d-2], plus d >= 22 via (7/8)*u_d > 1
    # Check Gamma minimum > 7/8 on [1, 2] using 64 subintervals
    n_gam = 64
    for k in range(n_gam):
        u_ball = arb_interval(Fraction(1) + Fraction(k, n_gam), Fraction(1) + Fraction(k + 1, n_gam))
        assert u_ball.gamma() > Q(7, 8)
    # Check (7/8) * (d/4)^((d-4)/2) / Gamma(d/2) > 1 for d = 22, 23 (base of d -> d+2 induction)
    u22 = Q(7, 8) * (Q(22, 4) ** 9) / arb(11).gamma()
    u23 = Q(7, 8) * (Q(23, 4) ** Q(19, 2)) / Q(23, 2).gamma()
    assert u22 > 1 and u23 > 1

    min_t1_slack = None
    for d in range(6, 22):
        n_sub = 32
        for k in range(n_sub):
            p_lo = Fraction(d - 4) + Fraction(2 * k, n_sub)
            p_hi = Fraction(d - 4) + Fraction(2 * (k + 1), n_sub)
            pb = arb_interval(p_lo, p_hi)
            lhs = c_inf(d, pb) * (arb(2) ** (-pb / 2))
            rhs = arb(1) - pb * (arb(d - 2) - pb) / arb(2 * d)
            diff = lhs - rhs
            assert diff > 0, f"t=1 failed at d={d}, k={k}"
            if min_t1_slack is None or diff.lower() < min_t1_slack:
                min_t1_slack = diff.lower()

    # 5. d = 5 projection bound for p in [1, 6/5]: (7/5)^{p/2} < C_{5,inf}(p)
    min_d5_proj = None
    for k in range(20):
        pb = arb_interval(Fraction(1) + Fraction(k, 100), Fraction(1) + Fraction(k + 1, 100))
        diff = c_inf(5, pb) - (Q(7, 5) ** (pb / 2))
        assert diff > 0
        if min_d5_proj is None or diff.lower() < min_d5_proj:
            min_d5_proj = diff.lower()

    # 6. d = 5 NP base case for p in [6/5, 3] using 3-term hypergeometric bound:
    # Q_5(p, t) = 1 - p(3-p)/10 * t - p(p+2)(3-p)(p-1)/280 * t^2
    # h(t) = C_{5,inf}(p) * (2^{1-p/2} - (3-t)^{-p/2}) - Q_5(p, t)
    # h''(t) = -C_{5,inf}(p) * (p/2)*(p/2 + 1) * (3-t)^{-p/2 - 2} + p(p+2)(3-p)(p-1)/140
    # Note h''(t) is decreasing in t (since (3-t)^{-p/2-2} is increasing in t), so h''(t) <= h''(0)!
    min_d5_h2 = None
    min_d5_t0 = None
    min_d5_t1 = None
    n_d5 = 360
    for k in range(n_d5):
        p_lo = Fraction(6, 5) + Fraction(9 * k, 5 * n_d5)
        p_hi = Fraction(6, 5) + Fraction(9 * (k + 1), 5 * n_d5)
        pb = arb_interval(p_lo, p_hi)
        ci = c_inf(5, pb)
        # Concavity: -h''(0) > 0
        neg_h2_0 = ci * (pb / 2) * (pb / 2 + 1) * (arb(3) ** (-pb / 2 - 2)) - pb * (pb + 2) * (arb(3) - pb) * (pb - arb(1)) / arb(140)
        assert neg_h2_0 > 0, f"d=5 concavity failed at k={k}"
        if min_d5_h2 is None or neg_h2_0.lower() < min_d5_h2:
            min_d5_h2 = neg_h2_0.lower()
        # Endpoint t = 0
        ht0 = ci * (arb(2) ** (arb(1) - pb / 2) - arb(3) ** (-pb / 2)) - arb(1)
        assert ht0 > 0, f"d=5 t=0 failed at k={k}"
        if min_d5_t0 is None or ht0.lower() < min_d5_t0:
            min_d5_t0 = ht0.lower()
        # Endpoint t = 1
        q1 = arb(1) - pb * (arb(3) - pb) / arb(10) - pb * (pb + 2) * (arb(3) - pb) * (pb - arb(1)) / arb(280)
        ht1 = ci * (arb(2) ** (-pb / 2)) - q1
        assert ht1 > 0, f"d=5 t=1 failed at k={k}"
        if min_d5_t1 is None or ht1.lower() < min_d5_t1:
            min_d5_t1 = ht1.lower()

    return {
        "d10_step_exact": str(step_d10),
        "t0_slacks_d6_to_d11": t0_slacks,
        "d6_deriv_lb": arb_str_lo(d6_deriv_lb, 8),
        "d7_deriv_lb": arb_str_lo(d7_deriv_lb, 8),
        "u22_lb": arb_str_lo(u22, 8),
        "u23_lb": arb_str_lo(u23, 8),
        "min_t1_slack_d6_to_d21": arb_str_lo(min_t1_slack, 8),
        "d5_proj_min_slack": arb_str_lo(min_d5_proj, 8),
        "d5_np_min_neg_h2_0": arb_str_lo(min_d5_h2, 8),
        "d5_np_min_t0_slack": arb_str_lo(min_d5_t0, 8),
        "d5_np_min_t1_slack": arb_str_lo(min_d5_t1, 8),
    }


def verify_all_d_ge_50() -> dict:
    """Block 4: Certify the closed-form monotone constants for ALL d >= 50."""
    # Concave upper bound L(nu) = log(2) - (1/2)log(31/20) + nu*log(2/e) + (1/3)log(nu) + 1/(12*nu)
    # Tangent at nu = 19 (d = 40):
    nu0 = arb(19)
    L19 = arb(2).log() - Q(1, 2) * Q(31, 20).log() + nu0 * (arb(2) / arb(1).exp()).log() + Q(1, 3) * nu0.log() + arb(1) / (arb(12) * nu0)
    Lp19 = (arb(2) / arb(1).exp()).log() + arb(1) / (arb(3) * nu0) - arb(1) / (arb(12) * nu0 * nu0)
    # Certify linear upper bound L(nu) <= A_lin - B_lin * d for all d >= 40:
    # A_lin = 142/100, B_lin = 14475/100000 = 579/4000
    # L(19) + Lp19 * ((d-2)/2 - 19) = (L19 - 20*Lp19) + (Lp19/2)*d
    B_lin = Q(579, 4000)
    A_lin = Q(142, 100)
    assert Lp19 / 2 < -B_lin
    assert L19 + arb(40) * B_lin < A_lin

    # For all d >= 50, p in [d-4, d-1]:
    # 1. Check s0 = 13/5 Holder threshold:
    # Main/Th <= exp(-r * (g(y) - h0)).
    # For d >= 50, p/(d+2) >= 46/52 = 23/26, r = p/2 >= 23.
    s0 = Fraction(13, 5)
    h0 = (frac_to_arb(s0) - 2) / 2 - (frac_to_arb(s0) / 2).log()
    w_min = arb(4) * Q(23, 26) / frac_to_arb(s0)
    y_min = ((arb(1) + w_min).sqrt() - arb(1)) / 2
    g_min = (arb(1) + y_min).log() - y_min / (arb(2) * (arb(1) + y_min))
    assert g_min > h0
    main_th_ub_50 = (-arb(23) * (g_min - h0)).exp()

    # Tail_simple / Th at s0 = 13/5 for d >= 50:
    # log(Tail_simple / Th) <= log(2) - log(0.3*(d-1)) - (1/2)log(4*pi/p)
    #   + (p/2)*(log(s0*e/4 * (d-2)^2/(d*(d-4))) + h0) + s0*(A_lin - B_lin*d)
    # For d >= 50: (d-2)^2/(d*(d-4)) <= 48^2/(50*46) = 576/575.
    # Also p <= d-1, and coefficient C_p := log(s0*e/4 * 576/575) + h0 > 0, so (p/2)*C_p <= ((d-1)/2)*C_p.
    # And -(1/2)log(4*pi/p) - log(0.3*(d-1)) = (1/2)log(p/(4*pi)) - log(0.3*(d-1)) <= -(1/2)log(d-1) - log(0.3*sqrt(4*pi))
    # since p <= d-1!
    C_p = (frac_to_arb(s0) * arb(1).exp() / 4 * Q(576, 575)).log() + h0
    assert C_p > 0
    net_slope_s0 = C_p / 2 - frac_to_arb(s0) * B_lin
    assert net_slope_s0 < 0  # Strictly decreasing in d for ALL d >= 50!
    log_tail_th_50 = (
        arb(2).log()
        - (Q(3, 10) * (arb(4) * arb.pi()).sqrt()).log()
        - Q(1, 2) * arb(49).log()
        + Q(49, 2) * C_p
        + frac_to_arb(s0) * (A_lin - arb(50) * B_lin)
    )
    tail_th_ub_50 = log_tail_th_50.exp()
    sum_th_ub_50 = main_th_ub_50 + tail_th_ub_50
    assert sum_th_ub_50 < 1

    # 2. Check s in [13/5, 6] for all d >= 50:
    # Main(d, p, s) <= Main(d, p, 6) <= exp(-23 * g(y_{50,6}))
    w6_min = arb(4) * Q(23, 26) / arb(6)
    y6_min = ((arb(1) + w6_min).sqrt() - arb(1)) / 2
    g6_min = (arb(1) + y6_min).log() - y6_min / (arb(2) * (arb(1) + y6_min))
    main_6_ub_50 = (-arb(23) * g6_min).exp()

    # Peak of s^{p/2} exp(s * L(nu)) over s > 0 gives base B(d) = (d-2)^2 / (8 * d * (B_lin*d - A_lin))!
    # Check B(50) < 1 and strictly decreasing for d >= 50 (since (d-2)/d < 1 and (d-2)/(B_lin*d - A_lin)
    # has derivative (2*B_lin - A_lin) / (B_lin*d - A_lin)^2 < 0 since 2*B_lin = 0.2895 < 1.42 = A_lin!!
    # Wait: check sign of derivative of (d-2)^2 / (d*(B_lin*d - A_lin))!
    # Write (1 - 2/d) * (d-2)/(B_lin*d - A_lin): wait (1-2/d) increases while (d-2)/(B*d-A) decreases!
    # Check exact rational derivative of f(d) = (d-2)^2 / (d*(B*d - A)):
    # f'(d) has numerator 2(d-2)*d*(Bd-A) - (d-2)^2*(2Bd - A)
    #   = (d-2) * [2Bd^2 - 2Ad - (2Bd^2 - 4Bd - Ad + 2A)]
    #   = (d-2) * [(4B - A)*d - 2A] < 0 FOR ALL d >= 2 BECAUSE 4*B_lin = 0.579 < 1.42 = A_lin!!
    assert 4 * B_lin < A_lin
    base_pk_50 = Q(48 * 48, 8 * 50) / (arb(50) * B_lin - A_lin)
    assert base_pk_50 < 1
    # Since base_pk(d) < base_pk_50 < 1 and p/2 >= 23, base_pk(d)^{p/2} <= base_pk_50^23!
    # Prefactor 2 / (0.3*(d-1) * sqrt(4*pi/p)) <= 2 / (0.3 * sqrt(4*pi) * sqrt(d-1)) <= 2 / (0.3 * sqrt(4*pi) * 7)!
    tail_pk_ub_50 = (
        arb(2)
        / (Q(3, 10) * (arb(4) * arb.pi()).sqrt() * arb(7))
        * (base_pk_50 ** 23)
    )
    sum_mid_ub_50 = main_6_ub_50 + tail_pk_ub_50
    assert sum_mid_ub_50 < 1

    # 3. Check s >= 6 for all d >= 50:
    # dlog(s*Tail_simple)/ds|_6 <= (d+1)/12 + A_lin - B_lin*d = (A_lin + 1/12) - (B_lin - 1/12)*d
    assert B_lin > Q(1, 12)
    dlog6_50 = (A_lin + Q(1, 12)) - (B_lin - Q(1, 12)) * arb(50)
    assert dlog6_50 < 0
    # Tail_simple(d, p, 6) <= prefactor * (6*e/4 * 576/575)^{(d-1)/2} * exp(6*(A_lin - B_lin*d))
    C_p6 = (arb(6) * arb(1).exp() / 4 * Q(576, 575)).log()
    assert C_p6 / 2 - arb(6) * B_lin < 0
    log_tail6_50 = (
        arb(2).log()
        - (arb(2) * (arb(4) * arb.pi()).sqrt()).log()  # denom at s=6: 3(d-1) - p >= 2(d-1)
        - Q(1, 2) * arb(49).log()
        + Q(49, 2) * C_p6
        + arb(6) * (A_lin - arb(50) * B_lin)
    )
    tail6_ub_50 = log_tail6_50.exp()
    assert tail6_ub_50 < arb(1) - main_6_ub_50

    return {
        "L19_ub": arb_str_hi(L19, 10),
        "Lp19_ub": arb_str_hi(Lp19, 10),
        "net_slope_s0_ub": arb_str_hi(net_slope_s0, 10),
        "sum_th_ub_50": arb_str_hi(sum_th_ub_50, 10),
        "base_pk_50_ub": arb_str_hi(base_pk_50, 10),
        "sum_mid_ub_50": arb_str_hi(sum_mid_ub_50, 10),
        "dlog6_50_ub": arb_str_hi(dlog6_50, 10),
        "tail6_over_1_minus_main6_ub_50": arb_str_hi(tail6_ub_50 / (arb(1) - main_6_ub_50), 10),
    }


def verify_intermediate_d_10_to_49() -> dict:
    """Block 5: Closed-form Arb certification (zero quadrature) for all d in {10, ..., 49}."""
    s0 = Fraction(13, 5)
    s1 = Fraction(6, 1)
    min_th_slack = None
    min_mid_slack = None
    min_tail_slack = None
    min_dlog6_neg = None
    total_boxes = 0

    for d in range(10, 50):
        lr = log_rho_exact(d)
        # Check dlog(s*Tail)/ds|_6 < 0 for all p <= d-1
        dlog6 = (Q(d - 1, 2) + 1) / arb(6) + lr
        assert dlog6 < 0, f"dlog6 >= 0 at d={d}"
        if min_dlog6_neg is None or (-dlog6).lower() < min_dlog6_neg:
            min_dlog6_neg = (-dlog6).lower()

        # Partition p in [d-4, d-1] into Arb subintervals
        n_p = 240 if d == 10 else (60 if d <= 15 else 24)
        n_s = 60 if d <= 15 else 24
        for kp in range(n_p):
            p_lo = Fraction(d - 4) + Fraction(3 * kp, n_p)
            p_hi = Fraction(d - 4) + Fraction(3 * (kp + 1), n_p)
            pb = arb_interval(p_lo, p_hi)
            total_boxes += 1

            # (a) s = 13/5 vs Holder threshold
            th = holder_thresh_2(pb, s0)
            tot0 = main_bound_ratio(d, pb, frac_to_arb(s0)) + tail_bound_ratio(d, pb, frac_to_arb(s0))
            slack_th = th - tot0
            assert slack_th > 0, f"s0 Holder failed at d={d}, kp={kp}"
            if min_th_slack is None or slack_th.lower() < min_th_slack:
                min_th_slack = slack_th.lower()

            # (b) s in [13/5, 6]
            for ks in range(n_s):
                sa = s0 + (s1 - s0) * Fraction(ks, n_s)
                sb = s0 + (s1 - s0) * Fraction(ks + 1, n_s)
                s_ball = arb_interval(sa, sb)
                # Main is strictly increasing in s, so on [sa, sb] bound by sb
                tot_s = main_bound_ratio(d, pb, frac_to_arb(sb)) + tail_bound_ratio(d, pb, s_ball)
                slack_m = arb(1) - tot_s
                assert slack_m > 0, f"[13/5,6] failed at d={d}, kp={kp}, ks={ks}"
                if min_mid_slack is None or slack_m.lower() < min_mid_slack:
                    min_mid_slack = slack_m.lower()

            # (c) s >= 6: check Tail(6) < 1 - Main(6)
            m6 = main_bound_ratio(d, pb, arb(6))
            t6 = tail_bound_ratio(d, pb, arb(6))
            slack_t = (arb(1) - m6) - t6
            assert slack_t > 0, f"s>=6 failed at d={d}, kp={kp}"
            if min_tail_slack is None or slack_t.lower() < min_tail_slack:
                min_tail_slack = slack_t.lower()

    return {
        "d_range": [10, 49],
        "p_boxes_checked": total_boxes,
        "min_th_slack": arb_str_lo(min_th_slack, 10),
        "min_mid_slack": arb_str_lo(min_mid_slack, 10),
        "min_tail6_slack": arb_str_lo(min_tail_slack, 10),
        "min_neg_dlog6": arb_str_lo(min_dlog6_neg, 10),
    }


def precompute_j_grid(
    d: int, s_frac: Fraction, t_cut: int, n_fine: int = 400, n_coarse: int = 400
) -> tuple[Fraction, list[tuple[arb, arb]]]:
    """Precompute rigorous Arb upper bounds on |j_nu(t)|^s on a two-zone grid.

    Rigorous pointwise-plus-Lipschitz enclosure (zero Bessel ball-inflation):
      - For tb <= t_mono (< j_{nu,1}): j_nu is positive and strictly decreasing,
        so sup_{[ta,tb]} |j_nu| = j_nu(ta).
      - For tb > t_mono: by j_nu'(t) = -(t/d) j_{nu+1}(t), for every t in [ta, tb]
        with midpoint tm = (ta+tb)/2 and half-width hw = (tb-ta)/2:
          |j_nu(t)| <= |j_nu(tm)| + hw * (tb/d) * sup_{[ta,tb]} |j_{nu+1}|,
        where |j_{nu+1}(tau)| <= min(1, C_Sonin(d+2, ta) * ta^{-(d+1)/2}) when ta > t1(d+2).
        Also capped by min(1, C_Sonin(d, ta) * ta^{-(d-1)/2}) when ta > t1(d).
    """
    nu = Q(d - 2, 2)
    t1_d_sq = nu * nu - Q(1, 4)
    nu_next = Q(d, 2)
    t1_next_sq = nu_next * nu_next - Q(1, 4)
    sa = frac_to_arb(s_frac)
    delta = Fraction(1, 100)
    t_mono = Fraction(3, 1) if d == 3 else Fraction(4, 1)
    t_mid = Fraction(4, 1) if d == 3 else Fraction(8, 1)

    grid = []
    zones = [
        (delta, t_mid, n_fine),
        (t_mid, Fraction(t_cut), n_coarse),
    ]
    for z_a, z_b, n_steps in zones:
        h = (z_b - z_a) / n_steps
        ha = frac_to_arb(h)
        hw = ha / 2
        for k in range(n_steps):
            ta = z_a + h * k
            tb = z_a + h * (k + 1)
            if tb <= t_mono:
                ta_a = frac_to_arb(ta)
                j_val = (ta_a.sin() / ta_a) if d == 3 else j_nu_normalized(nu, ta_a)
                assert j_val > 0
                j_abs_hi = arb(j_val.upper())
            else:
                ta_a = frac_to_arb(ta)
                tb_a = frac_to_arb(tb)
                tm_a = frac_to_arb((ta + tb) / 2)
                j_mid = (tm_a.sin() / tm_a) if d == 3 else j_nu_normalized(nu, tm_a)
                # Derivative bound |j_nu'(tau)| <= (tb/d) * sup |j_{nu+1}|
                j_next_ub = arb(1)
                if ta_a * ta_a > t1_next_sq + Q(1, 4):
                    son_next = sonin_c_const(d + 2, ta_a) * (ta_a ** Q(-(d + 1), 2))
                    if son_next < j_next_ub:
                        j_next_ub = arb(son_next.upper())
                lip_err = hw * (tb_a / arb(d)) * j_next_ub
                j_abs_hi = arb((arb(j_mid.abs_upper()) + lip_err).upper())
                if ta_a * ta_a > t1_d_sq + Q(1, 4):
                    son_cur = sonin_c_const(d, ta_a) * (ta_a ** Q(-(d - 1), 2))
                    if son_cur < j_abs_hi:
                        j_abs_hi = arb(son_cur.upper())
                if j_abs_hi > 1:
                    j_abs_hi = arb(1)
            w = arb(((j_abs_hi ** sa) * ha).upper())
            grid.append((frac_to_arb(tb), w))
    return delta, grid


def eval_psi_upper_from_grid(
    d: int, p_ball: arb, s_frac: Fraction, t_cut: int, delta: Fraction, grid: list[tuple[arb, arb]]
) -> arb:
    """Evaluate rigorous Arb upper bound on Psi_{d,p}(s) for p in p_ball (requires p >= 1)."""
    sa = frac_to_arb(s_frac)
    delta_a = frac_to_arb(delta)
    acc = (delta_a ** p_ball) / p_ball
    pm1 = p_ball - 1
    for tb_a, w in grid:
        term = w * (tb_a ** pm1)
        acc = acc + arb(term.upper())
    t_cut_a = arb(t_cut)
    c_son = sonin_c_const(d, t_cut_a)
    rho_cut = c_son * (t_cut_a ** Q(-(d - 1), 2))
    denom = sa * Q(d - 1, 2) - p_ball
    assert denom > 0
    tail = (rho_cut ** sa) * (t_cut_a ** p_ball) / denom
    total = (sa ** (p_ball / 2)) * (acc + arb(tail.upper()))
    return arb(total.upper())


def verify_small_dimensions() -> dict:
    """Block 6: Rigorous Arb interval quadrature certification for d in {3, 5, 6, 7, 8, 9}."""
    results = {}
    s83 = Fraction(8, 3)
    s4 = Fraction(4, 1)

    # --- d = 3, p in [1, 2] ---
    delta3_83, grid3_83 = precompute_j_grid(3, s83, t_cut=24, n_fine=400, n_coarse=400)
    delta3_4, grid3_4 = precompute_j_grid(3, s4, t_cut=16, n_fine=400, n_coarse=300)
    n_p3 = 400
    min_d3_83 = None
    min_d3_mid = None
    for k in range(n_p3):
        pb = arb_interval(Fraction(1) + Fraction(k, n_p3), Fraction(1) + Fraction(k + 1, n_p3))
        target = (arb(2) ** (pb / 2 - 1)) * arb.pi().sqrt() * (pb / 2).gamma() / ((arb(3) - pb) / 2).gamma()
        psi83_ub = eval_psi_upper_from_grid(3, pb, s83, 24, delta3_83, grid3_83)
        psi4_ub = eval_psi_upper_from_grid(3, pb, s4, 16, delta3_4, grid3_4)
        two_minus_p = arb(2) - pb
        lhs83 = two_minus_p * psi83_ub
        rhs83 = holder_thresh_2(pb, s83) * target
        slack83 = rhs83 - lhs83
        assert slack83 > 0, f"d=3 s=8/3 failed at k={k}"
        if min_d3_83 is None or slack83.lower() < min_d3_83:
            min_d3_83 = slack83.lower()

        mf = holder_mid_factor(pb, s83, s4)
        slack_m1 = target - mf * lhs83
        slack_m2 = target - mf * (two_minus_p * psi4_ub)
        assert slack_m1 > 0 and slack_m2 > 0, f"d=3 mid failed at k={k}"
        sm = slack_m1.lower() if slack_m1.lower() < slack_m2.lower() else slack_m2.lower()
        if min_d3_mid is None or sm < min_d3_mid:
            min_d3_mid = sm

    # d = 3, s >= 4 analytic tail: (2-p)*(1 + tail4(p)) < (2-p)*D_3(p) = sqrt(pi) / (3^{p/2} Gamma((3-p)/2))
    assert Q(1, 4) - arb.pi().log() < 0
    min_d3_tail = None
    n_t3 = 200
    for k in range(n_t3):
        pb = arb_interval(Fraction(1) + Fraction(k, n_t3), Fraction(1) + Fraction(k + 1, n_t3))
        tail4 = (arb(4) ** (pb / 2)) * (arb.pi() ** (pb - 4)) / ((arb(4) - pb) * psi_inf(3, pb))
        rhs = arb.pi().sqrt() / ((arb(3) ** (pb / 2)) * ((arb(3) - pb) / 2).gamma())
        slack = rhs - (arb(2) - pb) * (arb(1) + tail4)
        assert slack > 0, f"d=3 s>=4 failed at k={k}"
        if min_d3_tail is None or slack.lower() < min_d3_tail:
            min_d3_tail = slack.lower()

    results["d3"] = {
        "p_boxes": n_p3,
        "min_slack_s83": arb_str_lo(min_d3_83, 8),
        "min_slack_mid_83_4": arb_str_lo(min_d3_mid, 8),
        "min_slack_tail_s_ge_4": arb_str_lo(min_d3_tail, 8),
    }

    # --- d = 5, p in [1, 6/5], s in [7/5, 2] ---
    s75 = Fraction(7, 5)
    s2 = Fraction(2, 1)
    delta5_75, grid5_75 = precompute_j_grid(5, s75, t_cut=24, n_fine=500, n_coarse=300)
    delta5_2, grid5_2 = precompute_j_grid(5, s2, t_cut=18, n_fine=500, n_coarse=250)
    n_p5_proj = 60
    min_d5_75 = None
    for k in range(n_p5_proj):
        pb = arb_interval(Fraction(1) + Fraction(k, 5 * n_p5_proj), Fraction(1) + Fraction(k + 1, 5 * n_p5_proj))
        pinf = psi_inf(5, pb)
        mf = holder_mid_factor(pb, s75, s2)
        p75_ub = eval_psi_upper_from_grid(5, pb, s75, 24, delta5_75, grid5_75)
        p2_ub = eval_psi_upper_from_grid(5, pb, s2, 18, delta5_2, grid5_2)
        sl1 = pinf - mf * p75_ub
        sl2 = pinf - mf * p2_ub
        assert sl1 > 0 and sl2 > 0, f"d=5 [7/5,2] failed at k={k}"
        sl = sl1.lower() if sl1.lower() < sl2.lower() else sl2.lower()
        if min_d5_75 is None or sl < min_d5_75:
            min_d5_75 = sl
    results["d5_proj_interval_75_2"] = {
        "p_boxes": n_p5_proj,
        "min_slack": arb_str_lo(min_d5_75, 8),
    }

    # --- d in {5, 6, 7, 8, 9}, p in [d-4, d-1] ---
    for d in [5, 6, 7, 8, 9]:
        lr = log_rho_exact(d)
        dlog4 = (Q(d - 1, 2) + 1) / arb(4) + lr
        assert dlog4 < 0, f"dlog4 >= 0 at d={d}"

        n_p = 450 if d == 5 else 180
        t_cut_83 = 22 if d <= 6 else 24
        t_cut_4 = 16 if d <= 6 else 18

        delta_83, grid_83 = precompute_j_grid(d, s83, t_cut=t_cut_83, n_fine=800 if d == 5 else 450, n_coarse=300)
        delta_4, grid_4 = precompute_j_grid(d, s4, t_cut=t_cut_4, n_fine=800 if d == 5 else 450, n_coarse=250)

        min_s83 = None
        min_mid = None
        min_tail4 = None
        for k in range(n_p):
            p_lo = Fraction(d - 4) + Fraction(3 * k, n_p)
            p_hi = Fraction(d - 4) + Fraction(3 * (k + 1), n_p)
            pb = arb_interval(p_lo, p_hi)
            pinf = psi_inf(d, pb)
            p83_ub = eval_psi_upper_from_grid(d, pb, s83, t_cut_83, delta_83, grid_83)
            p4_ub = eval_psi_upper_from_grid(d, pb, s4, t_cut_4, delta_4, grid_4)

            sl83 = holder_thresh_2(pb, s83) - p83_ub / pinf
            assert sl83 > 0, f"d={d} s=8/3 failed at k={k}"
            if min_s83 is None or sl83.lower() < min_s83:
                min_s83 = sl83.lower()

            mf = holder_mid_factor(pb, s83, s4)
            slm1 = arb(1) - mf * (p83_ub / pinf)
            slm2 = arb(1) - mf * (p4_ub / pinf)
            assert slm1 > 0 and slm2 > 0, f"d={d} mid failed at k={k}"
            slm = slm1.lower() if slm1.lower() < slm2.lower() else slm2.lower()
            if min_mid is None or slm < min_mid:
                min_mid = slm

            m4 = main_bound_ratio(d, pb, arb(4))
            t4 = tail_bound_ratio(d, pb, arb(4))
            slt = (arb(1) - m4) - t4
            assert slt > 0, f"d={d} s>=4 failed at k={k}"
            if min_tail4 is None or slt.lower() < min_tail4:
                min_tail4 = slt.lower()

        results[f"d{d}"] = {
            "p_boxes": n_p,
            "dlog4_ub": arb_str_hi(dlog4, 8),
            "min_slack_s83_ratio": arb_str_lo(min_s83, 8),
            "min_slack_mid_ratio": arb_str_lo(min_mid, 8),
            "min_slack_tail4_ratio": arb_str_lo(min_tail4, 8),
        }

    return results


def frac_floor_dec(fr: Fraction, decimals: int = 28) -> str:
    """Exact outward-downward decimal string <= fr (integer arithmetic only)."""
    scale = 10 ** decimals
    q = (fr.numerator * scale) // fr.denominator
    assert Fraction(q, scale) <= fr
    sign = "-" if q < 0 else ""
    qa = abs(q)
    return f"{sign}{qa // scale}.{qa % scale:0{decimals}d}"


def frac_ceil_dec(fr: Fraction, decimals: int = 28) -> str:
    """Exact outward-upward decimal string >= fr (integer arithmetic only)."""
    scale = 10 ** decimals
    q = -((-fr.numerator * scale) // fr.denominator)
    assert Fraction(q, scale) >= fr
    sign = "-" if q < 0 else ""
    qa = abs(q)
    return f"{sign}{qa // scale}.{qa % scale:0{decimals}d}"


def certify_phase_transitions() -> dict:
    """Block 7: Rigorous 28-decimal outward-rounded Arb bisection brackets for q_d^* = -p_d^*."""
    transitions = {}
    for d in [3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20]:
        if d == 4:
            # Exact algebraic equality C_{4,2}(2) = C_{4,inf}(2) = 2
            diff = c_two(4, arb(2)) - c_inf(4, arb(2))
            assert diff.contains(0)
            transitions["4"] = {"q_star_exact": "-2", "p_star_lo": "2", "p_star_hi": "2"}
            continue
        lo = Fraction(7, 10) if d == 3 else Fraction(d - 2)
        hi = Fraction(9, 10) if d == 3 else (Fraction(d - 1) - Fraction(1, 1000))
        # Ensure bracket
        assert c_two(d, frac_to_arb(lo)) < c_inf(d, frac_to_arb(lo))
        assert c_two(d, frac_to_arb(hi)) > c_inf(d, frac_to_arb(hi))
        for _ in range(110):
            mid = (lo + hi) / 2
            val = c_two(d, frac_to_arb(mid)) - c_inf(d, frac_to_arb(mid))
            if val < 0:
                lo = mid
            else:
                assert val > 0
                hi = mid
        assert hi - lo < Fraction(1, 10 ** 30)
        transitions[str(d)] = {
            "p_star_lo": frac_floor_dec(lo, 28),
            "p_star_hi": frac_ceil_dec(hi, 28),
            "q_star_approx": "-" + frac_floor_dec(lo, 20),
        }
    return transitions


def main() -> int:
    self_path = Path(__file__).resolve()
    ast_res = check_ast_zero_float(self_path)
    sturm_res = verify_sturm_polynomial()
    np_res = verify_np_base_cases()
    all_d50_res = verify_all_d_ge_50()
    inter_res = verify_intermediate_d_10_to_49()
    small_res = verify_small_dimensions()
    trans_res = certify_phase_transitions()

    cert = {
        "ast_audit": ast_res,
        "sturm_polynomial": sturm_res,
        "np_base_cases": np_res,
        "all_d_ge_50": all_d50_res,
        "intermediate_d_10_to_49": inter_res,
        "small_dimensions": small_res,
        "phase_transitions": trans_res,
        "status": "ALL_PASS",
    }

    out_path = self_path.parent / "certificate.json"
    out_bytes = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode("utf-8")
    out_path.write_bytes(out_bytes)
    sha256 = hashlib.sha256(out_bytes).hexdigest()

    print(f"AST_AUDIT: {tuple(ast_res['tuple'])}")
    print(f"STURM_V4_AT_31_20: {sturm_res['V4_at_z_max_approx']} > 0")
    print(f"NP_BASE_d6_21_MIN_T1_SLACK: {np_res['min_t1_slack_d6_to_d21']}")
    print(f"ALL_D_GE_50_SUM_TH_UB: {all_d50_res['sum_th_ub_50']} < 1")
    print(f"ALL_D_GE_50_MID_UB: {all_d50_res['sum_mid_ub_50']} < 1")
    print(f"INTER_D10_49_MIN_TH_SLACK: {inter_res['min_th_slack']}")
    print(f"SMALL_D3_MIN_SLACKS: s83={small_res['d3']['min_slack_s83']}, mid={small_res['d3']['min_slack_mid_83_4']}, tail={small_res['d3']['min_slack_tail_s_ge_4']}")
    print(f"SMALL_D5_MIN_SLACKS: s83={small_res['d5']['min_slack_s83_ratio']}, mid={small_res['d5']['min_slack_mid_ratio']}, tail4={small_res['d5']['min_slack_tail4_ratio']}, proj75={small_res['d5_proj_interval_75_2']['min_slack']}")
    print(f"CERTIFICATE_SHA256: {sha256}")
    print("VERIFY_ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
