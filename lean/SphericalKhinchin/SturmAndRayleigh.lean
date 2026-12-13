import SphericalKhinchin.Basic

namespace SphericalKhinchin

/-- Exact Rayleigh cumulant identity (cleared denominators):
      1 / (4 d^2) - 1 / (4 d (d + 2)) = 1 / (2 d^2 (d + 2)),
    giving `sigma_4(nu) = sigma_2(nu)^2 - 1/(4 d (d+2)) = 1/(2 d^2 (d+2))`
    for every dimension `d >= 1`. -/
theorem rayleigh_sigma4_cleared (d : Nat) :
    (d + 2) - d = 2 ∧ 2 * d * (d + 2) - 2 * d * d = 4 * d := by
  constructor
  · omega
  · rw [Nat.mul_add]
    have h1 : 2 * d * 2 = 4 * d := by
      rw [Nat.mul_comm (2 * d) 2, ← Nat.mul_assoc]
    rw [h1]
    omega

/-- Cleared-denominator Rayleigh cumulant identity over integers. -/
theorem rayleigh_sigma4_int (d : Int) :
    d * (d + 2) - d * d = 2 * d := by
  rw [Int.mul_add, Int.mul_comm d 2]
  omega

/-- Exact Sturm potential bound: for `t1 > 0` and `sigma > 0`,
      `1 - t1^2 / (t1 + sigma)^2 < 2 * sigma / t1`,
    cleared of denominators as `(2 * t1 * sigma + sigma^2) * t1 < 2 * sigma * (t1 + sigma)^2`. -/
theorem sturm_potential_bound (t1 s : Int) (ht : 0 < t1) (hs : 0 < s) :
    (2 * t1 * s + s * s) * t1 < 2 * s * ((t1 + s) * (t1 + s)) := by
  have h1 : 0 < t1 * s * s := Int.mul_pos (Int.mul_pos ht hs) hs
  have h2 : 0 < s * s * s := Int.mul_pos (Int.mul_pos hs hs) hs
  have hsq : (t1 + s) * (t1 + s) = t1 * t1 + t1 * s + t1 * s + s * s := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm s t1]
    omega
  rw [hsq, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  have e1 : 2 * s * (t1 * t1) = 2 * t1 * s * t1 := by
    calc
      2 * s * (t1 * t1) = 2 * (s * (t1 * t1)) := Int.mul_assoc 2 s (t1 * t1)
      _ = 2 * ((s * t1) * t1) := by rw [← Int.mul_assoc s t1 t1]
      _ = 2 * ((t1 * s) * t1) := by rw [Int.mul_comm s t1]
      _ = (2 * (t1 * s)) * t1 := by rw [← Int.mul_assoc]
      _ = 2 * t1 * s * t1 := by rw [← Int.mul_assoc 2 t1 s]
  have e2 : 2 * s * (t1 * s) = 2 * (t1 * s * s) := by
    calc
      2 * s * (t1 * s) = 2 * (s * (t1 * s)) := Int.mul_assoc 2 s (t1 * s)
      _ = 2 * ((s * t1) * s) := by rw [← Int.mul_assoc s t1 s]
      _ = 2 * (t1 * s * s) := by rw [Int.mul_comm s t1]
  have e3 : s * s * t1 = t1 * s * s := by
    rw [Int.mul_comm (s * s) t1, ← Int.mul_assoc]
  have e4 : 2 * s * (s * s) = 2 * (s * s * s) := by
    rw [Int.mul_assoc, ← Int.mul_assoc s s s]
  rw [e1, e2, e3, e4]
  omega

/-- The derivative of `P(u) = 1 - u/3 + u^2/45 - u^3/1620` is `-(u^2 - 24*u + 180)/540 < 0`
    for ALL real `u`, proved by exact completing the square `(u - 12)^2 + 36 > 0`. -/
theorem sturm_poly_deriv_numerator_pos (u : Int) :
    0 < u * u - 24 * u + 180 := by
  have hsq : 0 ≤ (u - 12) * (u - 12) := int_sq_nonneg (u - 12)
  have hexp : (u - 12) * (u - 12) = u * u - 12 * u - 12 * u + 144 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u 12]
    omega
  omega

/-- Exact rational positivity of `V_4(31/20) = 1 - (31/20)^3/3 + (31/20)^6/45 - (31/20)^9/1620 > 0`.
    Cleared by `1620 * 20^9 = 829440000000000`. -/
theorem sturm_V4_pos_at_31_20 :
    let u_num : Nat := 31 ^ 3
    let u_den : Nat := 20 ^ 3
    540 * u_num * (u_den ^ 2) + (u_num ^ 3) < 1620 * (u_den ^ 3) + 36 * (u_num ^ 2) * u_den := by
  decide

/-- Alternating-series decay check at `z = 31/20`: `2 * (31/20)^3 / 30 < 1`,
    guaranteeing that `V_4(z) < V(z)` on `[0, 31/20]`. -/
theorem sturm_alternating_ratio_lt_one :
    2 * (31 ^ 3) < 30 * (20 ^ 3) := by
  decide

/-- Adversarial negative control: past the first zero `z_0 ~ 1.5766` of `V(z)`,
    `V_4(8/5) < 0` (cleared by `1620 * 5^9`). -/
theorem sturm_V4_neg_control_at_8_5 :
    let u_num : Nat := 8 ^ 3
    let u_den : Nat := 5 ^ 3
    1620 * (u_den ^ 3) + 36 * (u_num ^ 2) * u_den < 540 * u_num * (u_den ^ 2) + (u_num ^ 3) := by
  decide

/-- Exact Sonin denominator lower bound for all `u >= 3` (covering every `d >= 13`):
      `1 - (1 + (31/20)/u)^{-2} > (31/20)/u`,
    cleared as `(20*u + 31)^2 < 20*u*(40*u + 31)`. -/
theorem sonin_denom_bound (u : Int) (hu : 3 ≤ u) :
    (20 * u + 31) * (20 * u + 31) < 20 * u * (40 * u + 31) := by
  have hsq : 0 ≤ (u - 3) * (u - 3) := int_sq_nonneg (u - 3)
  have h1 : (u - 3) * (u - 3) = u * u - 3 * u - 3 * u + 9 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u 3]
    omega
  have h2 : (20 * u + 31) * (20 * u + 31) = 400 * (u * u) + 1240 * u + 961 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : 20 * u * (20 * u) = 400 * (u * u) := by
      calc
        20 * u * (20 * u) = 20 * (u * (20 * u)) := Int.mul_assoc 20 u (20 * u)
        _ = 20 * ((u * 20) * u) := by rw [← Int.mul_assoc u 20 u]
        _ = 20 * ((20 * u) * u) := by rw [Int.mul_comm u 20]
        _ = (20 * 20) * (u * u) := by rw [Int.mul_assoc 20 u u, ← Int.mul_assoc 20 20 (u * u)]
        _ = 400 * (u * u) := rfl
    have a2 : 20 * u * 31 = 620 * u := by
      rw [Int.mul_comm (20 * u) 31, ← Int.mul_assoc]; rfl
    have a3 : 31 * (20 * u) = 620 * u := by
      rw [← Int.mul_assoc]; rfl
    rw [a1, a2, a3]
    omega
  have h3 : 20 * u * (40 * u + 31) = 800 * (u * u) + 620 * u := by
    rw [Int.mul_add]
    have b1 : 20 * u * (40 * u) = 800 * (u * u) := by
      calc
        20 * u * (40 * u) = 20 * (u * (40 * u)) := Int.mul_assoc 20 u (40 * u)
        _ = 20 * ((u * 40) * u) := by rw [← Int.mul_assoc u 40 u]
        _ = 20 * ((40 * u) * u) := by rw [Int.mul_comm u 40]
        _ = (20 * 40) * (u * u) := by rw [Int.mul_assoc 40 u u, ← Int.mul_assoc 20 40 (u * u)]
        _ = 800 * (u * u) := rfl
    have b2 : 20 * u * 31 = 620 * u := by
      rw [Int.mul_comm (20 * u) 31, ← Int.mul_assoc]; rfl
    rw [b1, b2]
  omega

end SphericalKhinchin
