"""Adversarial pytest (-W error) verification suite for the complete sharp
negative-moment spherical Khinchin inequality in all dimensions d >= 3.
"""

from fractions import Fraction
import json
from pathlib import Path

from flint import arb, ctx, fmpq
import mpmath as mp
import pytest

from verify import verify_zero_float as vzf

ctx.prec = 256
mp.mp.dps = 40

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = REPO_ROOT / "verify" / "certificate.json"


def test_ast_zero_float_audit():
    res = vzf.check_ast_zero_float(REPO_ROOT / "verify" / "verify_zero_float.py")
    assert tuple(res["tuple"]) == (0, 0, 0)


def test_sturm_polynomial_positive_and_negative_control():
    # Positive certification on [0, 31/20]
    res = vzf.verify_sturm_polynomial()
    assert Fraction(res["V4_at_z_max_exact"]) > 0
    assert Fraction(res["ratio_k2_lt_1"]) < 1

    # Adversarial negative control: past the first zero z_0 ~ 1.5766, V_4(8/5) < 0
    z_bad = Fraction(8, 5)
    u_bad = z_bad ** 3
    v4_bad = Fraction(1) - u_bad / 3 + (u_bad ** 2) / 45 - (u_bad ** 3) / 1620
    assert v4_bad < 0


def test_hypergeometric_sign_regimes_and_negative_control():
    def poch(x: Fraction, k: int) -> Fraction:
        out = Fraction(1)
        for j in range(k):
            out *= x + j
        return out

    # Regime 1: p in [d-2, d-1) => all coefficients >= 0
    for d in [3, 4, 5, 6, 10]:
        for delta in [Fraction(0), Fraction(1, 2), Fraction(9, 10)]:
            p = Fraction(d - 2) + delta
            for k in range(1, 10):
                c_k = poch(p / 2, k) * poch((p - d + 2) / 2, k) / (poch(Fraction(d, 2), k))
                assert c_k >= 0

    # Regime 2: p in (d-4, d-2) => all k >= 1 coefficients strictly negative
    for d in [4, 5, 6, 8, 12]:
        for delta in [Fraction(1, 5), Fraction(1, 1), Fraction(9, 5)]:
            p = Fraction(d - 4) + delta
            for k in range(1, 10):
                c_k = poch(p / 2, k) * poch((p - d + 2) / 2, k) / (poch(Fraction(d, 2), k))
                assert c_k < 0

    # Adversarial negative control: p < d - 4 flips k = 2 coefficient POSITIVE
    for d in [5, 6, 10]:
        p_below = Fraction(d - 4) - Fraction(1, 10)
        c_2 = poch(p_below / 2, 2) * poch((p_below - d + 2) / 2, 2) / poch(Fraction(d, 2), 2)
        assert c_2 > 0


def test_d3_exact_elementary_kernel_and_pointwise_domination():
    # For d = 3, E|e_1 + t xi|^{-p} = ((1+t)^{2-p} - |1-t|^{2-p}) / (2(2-p)t)
    for p_str in ["1.1", "1.5", "1.9"]:
        p = mp.mpf(p_str)
        val_at_1 = (mp.mpf(2) ** (1 - p)) / (2 - p)
        for t_str in ["0.1", "0.5", "0.99", "1.01", "2.0", "5.0"]:
            t = mp.mpf(t_str)
            elem = ((1 + t) ** (2 - p) - abs(1 - t) ** (2 - p)) / (2 * (2 - p) * t)
            if t < 1:
                hyp = mp.hyp2f1(p / 2, (p - 1) / 2, mp.mpf("1.5"), t * t)
                assert abs(elem - hyp) < mp.mpf("1e-35")
            assert elem < val_at_1


def test_pointwise_domination_negative_control_below_d_minus_2():
    # Adversarial negative control: when p < d - 2, E|e_1 + t xi|^{-p} is DECREASING on [0, 1],
    # so the maximum is at t = 0, NOT at t = 1.
    for d, p_str in [(4, "1.5"), (5, "2.0"), (6, "3.5")]:
        p = mp.mpf(p_str)
        val_0 = mp.mpf(1)
        val_half = mp.hyp2f1(p / 2, (p - d + 2) / 2, mp.mpf(d) / 2, mp.mpf("0.25"))
        val_1 = mp.hyp2f1(p / 2, (p - d + 2) / 2, mp.mpf(d) / 2, mp.mpf(1))
        assert val_0 > val_half > val_1


def test_d5_np_base_negative_control_and_d6_exact_equality():
    # Adversarial negative control: at d = 5, p = 1, t = 0, NP base strictly fails (< 1),
    # confirming that the projection step on [1, 6/5] is genuinely needed for d = 5.
    val_d5_p1 = vzf.c_inf(5, arb(1)) * (arb(2).sqrt() - arb(3) ** vzf.Q(-1, 2))
    assert val_d5_p1 < 1

    # Exact equality at d = 6, p = 2, t = 0: C_{6,inf}(2)*(1 - 1/3) = (3/2)*(2/3) = 1
    val_d6_p2 = vzf.c_inf(6, arb(2)) * (arb(1) - vzf.Q(1, 3))
    assert (val_d6_p2 - 1).contains(0)


def test_critical_exponent_trichotomy_at_d_minus_2():
    # D_d(d-2) = C_{d,2}(d-2)/C_{d,inf}(d-2): > 1 for d=3, = 1 for d=4, < 1 for all d >= 5
    d3 = vzf.c_two(3, arb(1)) / vzf.c_inf(3, arb(1))
    d4 = vzf.c_two(4, arb(2)) / vzf.c_inf(4, arb(2))
    assert d3 > 1
    assert (d4 - 1).contains(0)
    for d in [5, 6, 7, 8, 10, 20, 50]:
        dd = vzf.c_two(d, arb(d - 2)) / vzf.c_inf(d, arb(d - 2))
        assert dd < 1


def test_quadratic_shift_and_s_monotonicity():
    # Verify s * (1 - Main(d, p, s)) is strictly increasing in s
    for d in [5, 10, 25]:
        p = arb(d - 3)
        prev = arb(0)
        for s_num in [13, 15, 20, 30, 50, 100]:
            s = vzf.Q(s_num, 5)
            cur = s * (arb(1) - vzf.main_bound_ratio(d, p, s))
            assert cur > prev
            prev = cur


def test_certificate_integrity_and_phase_transition_bounds():
    assert CERT_PATH.exists(), "Run verify/verify_zero_float.py first"
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    assert cert["status"] == "ALL_PASS"
    assert tuple(cert["ast_audit"]["tuple"]) == (0, 0, 0)

    # Check phase transitions lie strictly in (d-2, d-1) for all d >= 5
    for d in [5, 6, 7, 8, 9, 10, 12, 15, 20]:
        entry = cert["phase_transitions"][str(d)]
        lo = mp.mpf(entry["p_star_lo"])
        hi = mp.mpf(entry["p_star_hi"])
        assert d - 2 < lo < hi < d - 1
        assert hi - lo < mp.mpf("1e-27")

    # Negative control: check that shifting d = 3, p -> 2^- makes C_{3,2}(p) blow up
    assert vzf.c_two(3, vzf.Q(1999, 1000)) > arb(1000)


def test_adversarial_overtight_holder_threshold_fails():
    # Adversarial negative control: replacing Holder threshold by an artificially strict factor
    # strictly below the true ratio Psi_{5,1}(8/3)/Psi_{5,1}(inf) ~ 0.9595 MUST fail.
    pb = vzf.arb_interval(Fraction(1), Fraction(101, 100))
    d5, g5 = vzf.precompute_j_grid(5, Fraction(8, 3), t_cut=22, n_fine=400, n_coarse=200)
    ub = vzf.eval_psi_upper_from_grid(5, pb, Fraction(8, 3), 22, d5, g5)
    ratio = ub / vzf.psi_inf(5, pb)
    assert not (ratio < vzf.Q(95, 100))
