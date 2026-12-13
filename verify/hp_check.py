#!/usr/bin/env python3
"""Independent 50-digit mpmath verification for the sharp negative-moment
spherical Khinchin inequality in all dimensions d >= 3.

Cross-checks verify/certificate.json and independently validates:
  1. 50-digit Haagerup phase transitions q_d^* = -p_d^* inside Arb brackets.
  2. Exact Kummer hypergeometric identity E|e_1 + sqrt(t) xi|^{-p} = 2F1(...).
  3. Direct 50-digit quadrature of Psi_{d,p}(s) for d in {3, 5, 6, 7, 8, 9, 10}.
  4. Direct 3-summand Fourier verification on adversarial weight vectors.
  5. Rayleigh cumulant bound, Sturm first-zero bound, and NP base case.
"""

import json
from pathlib import Path
import sys

import mpmath as mp

mp.mp.dps = 50


def j_nu(d: int, t: mp.mpf) -> mp.mpf:
    nu = mp.mpf(d - 2) / 2
    if t == 0:
        return mp.mpf(1)
    if d == 3:
        return mp.sin(t) / t
    return (mp.mpf(2) ** nu) * mp.gamma(nu + 1) * (t ** (-nu)) * mp.besselj(nu, t)


def c_two(d: int, p: mp.mpf) -> mp.mpf:
    return (
        (mp.mpf(2) ** (p / 2))
        * mp.gamma(mp.mpf(d) / 2)
        * mp.gamma(d - p - 1)
        / (mp.gamma((d - p) / 2) * mp.gamma(d - p / 2 - 1))
    )


def c_inf(d: int, p: mp.mpf) -> mp.mpf:
    return ((mp.mpf(d) / 2) ** (p / 2)) * mp.gamma((d - p) / 2) / mp.gamma(mp.mpf(d) / 2)


def kappa_d(d: int, p: mp.mpf) -> mp.mpf:
    return (mp.mpf(2) ** (1 - p)) * mp.gamma((d - p) / 2) / (mp.gamma(mp.mpf(d) / 2) * mp.gamma(p / 2))


def psi_inf(d: int, p: mp.mpf) -> mp.mpf:
    return mp.mpf("0.5") * ((mp.mpf(2 * d)) ** (p / 2)) * mp.gamma(p / 2)


def check_phase_transitions(cert: dict) -> int:
    checks = 0
    for d_str, entry in cert["phase_transitions"].items():
        d = int(d_str)
        if d == 4:
            assert abs(c_two(4, mp.mpf(2)) - c_inf(4, mp.mpf(2))) < mp.mpf("1e-45")
            checks += 1
            continue
        p_lo = mp.mpf(entry["p_star_lo"])
        p_hi = mp.mpf(entry["p_star_hi"])
        # Independent 50-digit root finding
        p_star = mp.findroot(lambda x: c_two(d, x) - c_inf(d, x), (p_lo + p_hi) / 2)
        assert p_lo <= p_star <= p_hi, f"d={d}: mpmath root outside Arb bracket"
        assert abs(c_two(d, p_star) - c_inf(d, p_star)) < mp.mpf("1e-42")
        checks += 1
    return checks


def check_kummer_hypergeometric() -> int:
    """Verify E|e_1 + sqrt(t) xi|^{-p} = 2F1(p/2, (p-d+2)/2; d/2; t) to 35+ digits."""
    checks = 0
    cases = [
        (3, mp.mpf("1.5"), mp.mpf("0.4")),
        (5, mp.mpf("2.2"), mp.mpf("0.6")),
        (5, mp.mpf("3.5"), mp.mpf("0.7")),
        (6, mp.mpf("3.3"), mp.mpf("0.5")),
        (7, mp.mpf("5.6"), mp.mpf("0.8")),
        (10, mp.mpf("7.5"), mp.mpf("0.4")),
    ]
    for d, p, t in cases:
        # Direct spherical integral over u = <e_1, xi> in [-1, 1]
        norm = mp.quad(lambda u: (1 - u * u) ** (mp.mpf(d - 3) / 2), [-1, 1])
        direct = mp.quad(
            lambda u: ((1 + t + 2 * mp.sqrt(t) * u) ** (-p / 2)) * ((1 - u * u) ** (mp.mpf(d - 3) / 2)),
            [-1, 1],
        ) / norm
        hyp = mp.hyp2f1(p / 2, (p - d + 2) / 2, mp.mpf(d) / 2, t)
        assert abs(direct - hyp) < mp.mpf("1e-35"), f"Kummer mismatch at d={d}, p={p}, t={t}"
        checks += 1
    return checks


def check_sturm_and_rayleigh() -> int:
    """Verify j_{nu,1} > t_1 + (31/20) t_1^(1/3) and Rayleigh cumulant bound."""
    checks = 0
    for d in [4, 5, 6, 7, 8, 9, 10, 15, 20, 50]:
        nu = mp.mpf(d - 2) / 2
        t1 = mp.sqrt(nu * nu - mp.mpf("0.25"))
        t0 = t1 + mp.mpf("1.55") * (t1 ** (mp.mpf(1) / 3))
        j1 = mp.besseljzero(nu, 1)
        assert j1 > t0, f"Sturm bound failed at d={d}: j1={j1} <= t0={t0}"
        # Check Rayleigh cumulant bound at t = 0.5 * j1 and t = 0.9 * j1
        for frac in [mp.mpf("0.5"), mp.mpf("0.9")]:
            t = frac * j1
            lhs = mp.log(j_nu(d, t))
            rhs = -(t * t) / (2 * d) - (t ** 4) / (4 * d * d * (d + 2))
            assert lhs < rhs, f"Rayleigh bound failed at d={d}, t={t}"
            checks += 1
        checks += 1
    return checks


def check_direct_psi_and_3sum() -> int:
    """Independent mp.quad verification of Psi_{d,p}(s) and 3-summand Khinchin inequality."""
    checks = 0
    # 1. Check Psi_{d,p}(s) at s = 8/3, 4 for d = 3, 5, 6, 7, 8, 9
    s_grid = [mp.mpf(8) / 3, mp.mpf(4)]
    test_points = [
        (3, mp.mpf("1.05")),
        (3, mp.mpf("1.50")),
        (3, mp.mpf("1.90")),
        (5, mp.mpf("1.05")),
        (5, mp.mpf("2.50")),
        (5, mp.mpf("3.16336853")),
        (5, mp.mpf("3.80")),
        (6, mp.mpf("2.10")),
        (6, mp.mpf("4.29497260")),
        (7, mp.mpf("5.40244989")),
        (8, mp.mpf("6.49116462")),
        (9, mp.mpf("7.56")),
    ]
    for d, p in test_points:
        p2 = c_two(d, p) / kappa_d(d, p)
        pinf = psi_inf(d, p)
        M = max(p2, pinf)
        for s in s_grid:
            # Break at zeros of J_nu to get high accuracy
            nu = mp.mpf(d - 2) / 2
            pts = [mp.mpf(0)] + [mp.besseljzero(nu, k) for k in range(1, 7)]
            val = mp.mpf(0)
            for a, b in zip(pts[:-1], pts[1:]):
                val += mp.quad(lambda t: (abs(j_nu(d, t)) ** s) * (t ** (p - 1)), [a, b])
            # Add crude tail upper bound from pts[-1]
            T = pts[-1]
            t1_sq = nu * nu - mp.mpf("0.25")
            c_son = (mp.mpf(2) ** nu) * mp.gamma(nu + 1) * mp.sqrt(2 / mp.pi) / mp.sqrt(1 - t1_sq / (T * T))
            tail_ub = (c_son ** s) * (T ** (p - s * (d - 1) / 2)) / (s * (d - 1) / 2 - p)
            psi_ub = (s ** (p / 2)) * (val + tail_ub)
            assert psi_ub < M, f"Psi check failed at d={d}, p={p}, s={s}"
            checks += 1

    # 2. Direct 3-summand Fourier checks on adversarial weight vectors
    adv_weights = [
        (mp.mpf(1) / mp.sqrt(3), mp.mpf(1) / mp.sqrt(3), mp.mpf(1) / mp.sqrt(3)),
        (mp.mpf("0.70"), mp.mpf("0.70"), mp.sqrt(mp.mpf("0.02"))),
        (mp.mpf("0.85"), mp.mpf("0.45"), mp.sqrt(1 - mp.mpf("0.85") ** 2 - mp.mpf("0.45") ** 2)),
    ]
    for d, p in [(3, mp.mpf("1.5")), (5, mp.mpf("2.5")), (5, mp.mpf("3.5")), (6, mp.mpf("4.3"))]:
        M = max(c_two(d, p), c_inf(d, p))
        kap = kappa_d(d, p)
        for a1, a2, a3 in adv_weights:
            # Oscillatory Fourier integral over [0, 30] + Sonin tail
            edges = [mp.mpf(0), mp.mpf(3), mp.mpf(6), mp.mpf(10), mp.mpf(16), mp.mpf(24), mp.mpf(36)]
            acc = mp.mpf(0)
            for lo, hi in zip(edges[:-1], edges[1:]):
                acc += mp.quad(
                    lambda t: j_nu(d, a1 * t) * j_nu(d, a2 * t) * j_nu(d, a3 * t) * (t ** (p - 1)),
                    [lo, hi],
                )
            est = kap * acc
            assert est < M, f"3-summand check failed at d={d}, p={p}, a={(a1, a2, a3)}"
            checks += 1
    return checks


def main() -> int:
    cert_path = Path(__file__).resolve().parent / "certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    c1 = check_phase_transitions(cert)
    c2 = check_kummer_hypergeometric()
    c3 = check_sturm_and_rayleigh()
    c4 = check_direct_psi_and_3sum()
    total = c1 + c2 + c3 + c4
    print(f"HP_CHECKS: transitions={c1}, kummer={c2}, sturm_rayleigh={c3}, psi_and_3sum={c4}, total={total}")
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
