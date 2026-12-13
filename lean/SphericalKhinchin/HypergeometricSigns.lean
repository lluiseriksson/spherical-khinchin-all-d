namespace SphericalKhinchin

/-- Scaled rising factorial `prod_{j=0}^{k-1} (a + 2*j)` over integers (clearing factors of 2). -/
def poch2 (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => poch2 a k * (a + 2 * (k : Int))

/-- Regime 1 (Universal Pointwise Domination): when `p >= 0` and `p >= d - 2`,
    EVERY coefficient numerator `poch2(p, k) * poch2(p - d + 2, k)` is nonnegative. -/
theorem poch2_nonneg (a : Int) (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ poch2 a k
  | 0 => by simp [poch2]
  | k + 1 => by
    simp only [poch2]
    exact Int.mul_nonneg (poch2_nonneg a ha k) (by omega)

theorem hypergeom_coeff_nonneg_ge_dm2 (p d : Int) (hp : 0 ≤ p) (hpd : d - 2 ≤ p) (k : Nat) :
    0 ≤ poch2 p k * poch2 (p - d + 2) k :=
  Int.mul_nonneg (poch2_nonneg p hp k) (poch2_nonneg (p - d + 2) (by omega) k)

/-- Regime 2 (Universal Concavity / Linear Upper Bound): when `p > 0` and
    `d - 4 < p < d - 2`, EVERY coefficient for `k >= 1` is strictly negative. -/
theorem poch2_pos (a : Int) (ha : 0 < a) : ∀ k : Nat, 0 < poch2 a k
  | 0 => by simp [poch2]
  | k + 1 => by
    simp only [poch2]
    exact Int.mul_pos (poch2_pos a ha k) (by omega)

theorem poch2_neg_tail (a : Int) (ha_neg : a < 0) (ha_shift : 0 < a + 2) :
    ∀ k : Nat, poch2 a (k + 1) < 0
  | 0 => by
    simp only [poch2, Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.one_mul]
    exact ha_neg
  | k + 1 => by
    change poch2 a (k + 1) * (a + 2 * ((k + 1 : Nat) : Int)) < 0
    have hprev : poch2 a (k + 1) < 0 := poch2_neg_tail a ha_neg ha_shift k
    have hfac : 0 < a + 2 * ((k + 1 : Nat) : Int) := by omega
    have hpos : 0 < (-poch2 a (k + 1)) * (a + 2 * ((k + 1 : Nat) : Int)) :=
      Int.mul_pos (by omega) hfac
    have hneg : (-poch2 a (k + 1)) * (a + 2 * ((k + 1 : Nat) : Int)) =
        -(poch2 a (k + 1) * (a + 2 * ((k + 1 : Nat) : Int))) := Int.neg_mul _ _
    omega

theorem hypergeom_coeff_neg_in_d4_d2 (p d : Int) (hp : 0 < p)
    (hlo : d - 4 < p) (hhi : p < d - 2) (k : Nat) :
    poch2 p (k + 1) * poch2 (p - d + 2) (k + 1) < 0 := by
  have h1 : 0 < poch2 p (k + 1) := poch2_pos p hp (k + 1)
  have h2 : poch2 (p - d + 2) (k + 1) < 0 := poch2_neg_tail (p - d + 2) (by omega) (by omega) k
  have hpos : 0 < poch2 p (k + 1) * (-poch2 (p - d + 2) (k + 1)) := Int.mul_pos h1 (by omega)
  have hneg : poch2 p (k + 1) * (-poch2 (p - d + 2) (k + 1)) =
      -(poch2 p (k + 1) * poch2 (p - d + 2) (k + 1)) := Int.mul_neg _ _
  omega

/-- Cleared-denominator Bernoulli inequality over `Nat`:
    `(d + 2 * m) * d^m <= d * (d + 2)^m`. -/
theorem bernoulli_step_nat (d : Nat) : ∀ m : Nat, (d + 2 * m) * (d ^ m) ≤ d * ((d + 2) ^ m)
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_step_nat d m
    have h1 : (d + 2 * m) * (d ^ m) * (d + 2) ≤ d * ((d + 2) ^ m) * (d + 2) :=
      Nat.mul_le_mul_right (d + 2) ih
    have h2 : d * ((d + 2) ^ m) * (d + 2) = d * ((d + 2) ^ (m + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h2] at h1
    have hcoef : (d + 2 * (m + 1)) * d ≤ (d + 2 * m) * (d + 2) := by
      have hL : (d + 2 * (m + 1)) * d = d * d + (2 * m) * d + 2 * d := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        omega
      have hR : (d + 2 * m) * (d + 2) = d * d + (2 * m) * d + 2 * d + 4 * m := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hm2 : 2 * m * 2 = 4 * m := by
          rw [Nat.mul_comm (2 * m) 2, ← Nat.mul_assoc]
        have hd2 : d * 2 = 2 * d := Nat.mul_comm d 2
        omega
      omega
    have h3 : (d + 2 * (m + 1)) * (d ^ (m + 1)) ≤ (d + 2 * m) * (d ^ m) * (d + 2) := by
      have hL : (d + 2 * (m + 1)) * (d ^ (m + 1)) = ((d + 2 * (m + 1)) * d) * (d ^ m) := by
        rw [Nat.pow_succ, Nat.mul_comm (d ^ m) d, ← Nat.mul_assoc]
      have hR : (d + 2 * m) * (d ^ m) * (d + 2) = ((d + 2 * m) * (d + 2)) * (d ^ m) := by
        rw [Nat.mul_comm ((d + 2 * m) * (d ^ m)) (d + 2), ← Nat.mul_assoc,
            Nat.mul_comm (d + 2) (d + 2 * m)]
      rw [hL, hR]
      exact Nat.mul_le_mul_right (d ^ m) hcoef
    exact Nat.le_trans h3 h1

/-- Two-term cleared-denominator binomial lower bound over `Nat`:
    `(d^2 + 2*m*d + 2*m*(m-1)) * d^m <= d^2 * (d + 2)^m`. -/
theorem binomial2_step_nat (d : Nat) :
    ∀ m : Nat, (d * d + 2 * m * d + 2 * m * (m - 1)) * (d ^ m) ≤ d * d * ((d + 2) ^ m)
  | 0 => by simp
  | k + 1 => by
    have ih := binomial2_step_nat d k
    have h1 := Nat.mul_le_mul_right (d + 2) ih
    have h2 : d * d * ((d + 2) ^ k) * (d + 2) = d * d * ((d + 2) ^ (k + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h2] at h1
    have hcoef : (d * d + 2 * (k + 1) * d + 2 * (k + 1) * k) * d ≤
        (d * d + 2 * k * d + 2 * k * (k - 1)) * (d + 2) := by
      cases k with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_mul]
        rw [Nat.add_mul, Nat.mul_add]
        have hd2 : d * d * 2 = 2 * d * d := by
          rw [Nat.mul_comm (d * d) 2, ← Nat.mul_assoc]
        omega
      | succ j =>
        have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
        rw [hsub]
        have hL : (d * d + 2 * (j + 1 + 1) * d + 2 * (j + 1 + 1) * (j + 1)) * d =
            d * d * d + 2 * j * (d * d) + 4 * (d * d) + 2 * (j * j) * d + 6 * (j * d) + 4 * d := by
          have e1 : 2 * (j + 1 + 1) * d = 2 * j * d + 4 * d := by
            rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
          have e2 : 2 * (j + 1 + 1) * (j + 1) = 2 * (j * j) + 6 * j + 4 := by
            have s1 : 2 * (j + 1 + 1) = 2 * j + 4 := by omega
            rw [s1, Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 j j]
            omega
          rw [e1, e2, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          have a1 : 2 * j * d * d = 2 * j * (d * d) := Nat.mul_assoc (2 * j) d d
          have a2 : 4 * d * d = 4 * (d * d) := Nat.mul_assoc 4 d d
          have a3 : 6 * j * d = 6 * (j * d) := Nat.mul_assoc 6 j d
          omega
        have hR : (d * d + 2 * (j + 1) * d + 2 * (j + 1) * j) * (d + 2) =
            d * d * d + 2 * j * (d * d) + 4 * (d * d) + 2 * (j * j) * d + 6 * (j * d) + 4 * d +
            (4 * (j * j) + 4 * j) := by
          have e1 : 2 * (j + 1) * d = 2 * j * d + 2 * d := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          have e2 : 2 * (j + 1) * j = 2 * (j * j) + 2 * j := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc 2 j j]
          rw [e1, e2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
              Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          have a1 : 2 * j * d * d = 2 * j * (d * d) := Nat.mul_assoc (2 * j) d d
          have a2 : 2 * d * d = 2 * (d * d) := Nat.mul_assoc 2 d d
          have a3 : d * d * 2 = 2 * (d * d) := Nat.mul_comm (d * d) 2
          have a4 : 2 * j * d * 2 = 4 * (j * d) := by
            rw [Nat.mul_comm (2 * j * d) 2, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 4 j d]
          have a5 : 2 * d * 2 = 4 * d := by
            rw [Nat.mul_comm (2 * d) 2, ← Nat.mul_assoc]
          have a6 : 2 * j * d = 2 * (j * d) := Nat.mul_assoc 2 j d
          have a7 : 2 * (j * j) * 2 = 4 * (j * j) := by
            rw [Nat.mul_comm (2 * (j * j)) 2, ← Nat.mul_assoc]
          have a8 : 2 * j * 2 = 4 * j := by
            rw [Nat.mul_comm (2 * j) 2, ← Nat.mul_assoc]
          omega
        omega
    have h3 : (d * d + 2 * (k + 1) * d + 2 * (k + 1) * ((k + 1) - 1)) * (d ^ (k + 1)) ≤
        (d * d + 2 * k * d + 2 * k * (k - 1)) * (d ^ k) * (d + 2) := by
      have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]
      have hL : (d * d + 2 * (k + 1) * d + 2 * (k + 1) * k) * (d ^ (k + 1)) =
          ((d * d + 2 * (k + 1) * d + 2 * (k + 1) * k) * d) * (d ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm (d ^ k) d, ← Nat.mul_assoc]
      have hR : (d * d + 2 * k * d + 2 * k * (k - 1)) * (d ^ k) * (d + 2) =
          ((d * d + 2 * k * d + 2 * k * (k - 1)) * (d + 2)) * (d ^ k) := by
        rw [Nat.mul_comm ((d * d + 2 * k * d + 2 * k * (k - 1)) * (d ^ k)) (d + 2),
            ← Nat.mul_assoc, Nat.mul_comm (d + 2) (d * d + 2 * k * d + 2 * k * (k - 1))]
      rw [hL, hR]
      exact Nat.mul_le_mul_right (d ^ k) hcoef
    exact Nat.le_trans h3 h1

/-- Constructive left-cancellation for strict `Nat` multiplication (zero `Classical.choice`). -/
theorem nat_lt_of_mul_lt_mul_left {c a b : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : c * b ≤ c * a := Nat.mul_le_mul_left c hge
    omega

/-- Consequence for `D_{d+2}(d) / D_d(d-2) = 2 / (1 + 2/d)^(d/2 + 1) < 1`:
    for every `d >= 1`, `4 * d^(d + 2) < (d + 2)^(d + 2)`, i.e. `(1 + 2/d)^(d/2 + 1) > 2`. -/
theorem critical_ratio_step_strict (d : Nat) (hd : 1 ≤ d) :
    4 * (d ^ (d + 2)) < (d + 2) ^ (d + 2) := by
  have hspec := binomial2_step_nat d (d + 2)
  have hsub : (d + 2) - 1 = d + 1 := Nat.add_sub_cancel (d + 1) 1
  rw [hsub] at hspec
  have hbig : 4 * (d * d) < d * d + 2 * (d + 2) * d + 2 * (d + 2) * (d + 1) := by
    have e1 : 2 * (d + 2) * d = 2 * (d * d) + 4 * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 d d]
    have e2 : 2 * (d + 2) * (d + 1) = 2 * (d * d) + 6 * d + 4 := by
      rw [Nat.mul_add (2 * (d + 2)) d 1, e1]
      omega
    omega
  have hpos : 0 < d ^ (d + 2) := Nat.pow_pos (by omega)
  have hstrict : 4 * (d * d) * (d ^ (d + 2)) < d * d * ((d + 2) ^ (d + 2)) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbig hpos) hspec
  have hre : d * d * (4 * (d ^ (d + 2))) = 4 * (d * d) * (d ^ (d + 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (d * d) 4]
  rw [← hre] at hstrict
  exact nat_lt_of_mul_lt_mul_left hstrict

/-- Exact two-step ratio bound for `D_{d+2}(d) / D_d(d-2) = 2 / (1 + 2/d)^(d/2) < 1`:
    for every `d >= 3`, `4 * d^d < (d + 2)^d`, i.e., `(1 + 2/d)^(d/2) > 2`. -/
theorem critical_ratio_step_d_ge_3 (d : Nat) (hd : 3 ≤ d) :
    4 * (d ^ d) < (d + 2) ^ d := by
  have hspec := binomial2_step_nat d d
  obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  subst hk
  have hsub : k + 3 - 1 = k + 2 := by omega
  rw [hsub] at hspec
  have hbig : 4 * ((k + 3) * (k + 3)) <
      (k + 3) * (k + 3) + 2 * (k + 3) * (k + 3) + 2 * (k + 3) * (k + 2) := by
    have e0 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 3]; omega
    have e1 : 2 * (k + 3) * (k + 2) = 2 * (k * k) + 10 * k + 12 := by
      have s1 : 2 * (k + 3) = 2 * k + 6 := by omega
      rw [s1, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 k k, Nat.mul_comm (2 * k) 2]
      omega
    have e2 : 2 * (k + 3) * (k + 3) = 2 * ((k + 3) * (k + 3)) := Nat.mul_assoc 2 (k + 3) (k + 3)
    omega
  have hpos : 0 < (k + 3) ^ (k + 3) := Nat.pow_pos (by omega)
  have hstrict : 4 * ((k + 3) * (k + 3)) * ((k + 3) ^ (k + 3)) <
      (k + 3) * (k + 3) * ((k + 3 + 2) ^ (k + 3)) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbig hpos) hspec
  have hre : (k + 3) * (k + 3) * (4 * ((k + 3) ^ (k + 3))) =
      4 * ((k + 3) * (k + 3)) * ((k + 3) ^ (k + 3)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm ((k + 3) * (k + 3)) 4]
  rw [← hre] at hstrict
  exact nat_lt_of_mul_lt_mul_left hstrict

/-- Exact algebraic numerator bound underlying `(log D_d)'(0) < 0` for all `d >= 3`:
    `2 * d - 1 < d * (d - 1) * (d - 2)`, equivalently `d^2 * (d - 3) + 1 > 0`. -/
theorem h_prime_zero_numer_pos (d : Nat) (hd : 3 ≤ d) :
    2 * d - 1 < d * (d - 1) * (d - 2) := by
  obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  subst hk
  have h1 : k + 3 - 1 = k + 2 := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  have h3 : 2 * (k + 3) - 1 = 2 * k + 5 := by omega
  rw [h1, h2, h3]
  have e1 : (k + 3) * (k + 2) = k * k + 5 * k + 6 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 2]
    omega
  rw [e1, Nat.mul_add, Nat.mul_one]
  have e2 : (k * k + 5 * k + 6) * k = k * k * k + 5 * (k * k) + 6 * k := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 5 k k]
  rw [e2]
  omega

end SphericalKhinchin
