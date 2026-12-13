# Complete Resolution of the Sharp Negative Moment Spherical Khinchin Inequality and Haagerup Phase Transition in All Dimensions

Companion MIT verification repository for the manuscript:

> **Complete Resolution of the Sharp Negative Moment Spherical Khinchin Inequality and Haagerup Phase Transition in All Dimensions**
> Lluís Eriksson (Eriksson Lab, [airr.science](https://airr.science))

## Main Result

Let $\xi_1, \dots, \xi_n$ be independent random vectors uniformly distributed on the Euclidean unit sphere $S^{d-1} \subset \mathbb{R}^d$. We completely resolve all remaining open dimensions ($d = 3$ for $-2 < q < -1$, and every $d \ge 5$ for $-(d-1) < q < -(d-4)$ together with the Haagerup phase transition $q_d^*$) of Table 1 in Chasapis, Singh, and Tkocz (*Analysis & PDE* 17 (2024), 2509 to 2539), proving that for every integer $d \ge 1$ and every $q \in (-(d-1), 2)$:

$$c_d(q) = \min\bigl(c_{d,2}(q),\, c_{d,\infty}(q)\bigr) = \begin{cases} c_{d,2}(q), & -(d-1) < q \le q_d^*, \\ c_{d,\infty}(q), & q_d^* \le q < 2, \end{cases}$$

where $q_d^* \in (-(d-1), -(d-2))$ for all $d \ge 5$ obeys the exponential asymptotic $d - 1 + q_d^* = (1 + O(d^{-1}))\sqrt{d/(2\pi)}(2/e)^{d/2}$.

## Five Verification Layers

Run all five layers end to end with:

```bash
./run_all.sh
```

1. **Zero float exact $\mathbb{Q}$ and 256 bit Arb verifier (`verify/verify_zero_float.py`)**: passes an AST `(0, 0, 0)` audit (zero float literals, zero `float()` calls, zero floating point library imports) using `fractions.Fraction` and `python-flint` Arb ball arithmetic, emitting `verify/certificate.json`.
2. **Independent 50 digit `mpmath` verifier (`verify/hp_check.py`)**: independently cross checks all phase transition brackets, the Kummer spherical integral identity, Sturm and Rayleigh bounds, and direct quadrature of $\Psi_{d,p}(s)$ and three summand expectations (`HP_ALL_PASS`).
3. **Adversarial `pytest -W error` test suite (`tests/test_verification.py`)**: 10 unit and negative control tests confirming every sharp threshold and failure mode.
4. **Pure `Init` Lean 4.36.0 formalization (`lean/SphericalKhinchin/*.lean`)**: 32 pure-Init integer and discrete core theorems compiled with `-DwarningAsError=true`, zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice`, and axioms strictly within `{propext, Quot.sound}` (`lean/AuditAxioms.lean`).
5. **Self contained LaTeX manuscript (`paper/main.tex` -> `paper/main.pdf`)**: compiles with zero warnings, zero overfull/underfull boxes, and zero dashes in prose.
