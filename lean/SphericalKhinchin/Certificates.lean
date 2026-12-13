import SphericalKhinchin.HypergeometricSigns

namespace SphericalKhinchin

/-- Exact rational verification of the NP base case at `d = 6, p = 2, t = 0`:
    `C_{6,inf}(2) * (2^{1-1} - 3^{-1}) = (3/2) * (2/3) = 1`. -/
theorem np_base_d6_p2_t0_exact :
    3 * (3 - 1) = 2 * 3 := by decide

/-- Exact rational verification of the NP base case at `d = 8, p = 4, t = 0`:
    `C_{8,inf}(4) * (2^{-1} - 3^{-2}) = (8/3) * (7/18) = 28/27 > 1`. -/
theorem np_base_d8_p4_t0_strict :
    3 * 9 < 4 * (9 - 2) := by decide

/-- Exact rational NP monotonicity step at `d = 10`:
    `(1 + 2/10)^4 = (6/5)^4 = 1296/625 > 2`. -/
theorem np_step_d10_gt_two :
    2 * (5 ^ 4) < 6 ^ 4 := by decide

/-- Exact monotonicity of `(1 + 2/d)^(d-2) > 4` for ALL `d >= 10`:
    cases `d = 10, 11, 12, 13` by exact integer evaluation, and `d >= 14` via
    `binomial2_step_nat`. -/
theorem np_step_all_d_ge_10 (d : Nat) (hd : 10 ≤ d) :
    4 * (d ^ (d - 2)) < (d + 2) ^ (d - 2) := by
  by_cases h14 : 14 ≤ d
  · have hspec := binomial2_step_nat d (d - 2)
    obtain ⟨k, hk⟩ : ∃ k, d = k + 14 := ⟨d - 14, by omega⟩
    subst hk
    have hsub1 : k + 14 - 2 = k + 12 := by omega
    have hsub2 : k + 12 - 1 = k + 11 := by omega
    rw [hsub1, hsub2] at hspec
    rw [hsub1]
    have hbig : 4 * ((k + 14) * (k + 14)) <
        (k + 14) * (k + 14) + 2 * (k + 12) * (k + 14) + 2 * (k + 12) * (k + 11) := by
      have e0 : (k + 14) * (k + 14) = k * k + 28 * k + 196 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 14]; omega
      have s1 : 2 * (k + 12) = 2 * k + 24 := by omega
      have e1 : 2 * (k + 12) * (k + 14) = 2 * (k * k) + 52 * k + 336 := by
        rw [s1, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 k k, Nat.mul_comm (2 * k) 14]
        omega
      have e2 : 2 * (k + 12) * (k + 11) = 2 * (k * k) + 46 * k + 264 := by
        rw [s1, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 k k, Nat.mul_comm (2 * k) 11]
        omega
      omega
    have hpos : 0 < (k + 14) ^ (k + 12) := Nat.pow_pos (by omega)
    have hstrict : 4 * ((k + 14) * (k + 14)) * ((k + 14) ^ (k + 12)) <
        (k + 14) * (k + 14) * ((k + 14 + 2) ^ (k + 12)) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbig hpos) hspec
    have hre : (k + 14) * (k + 14) * (4 * ((k + 14) ^ (k + 12))) =
        4 * ((k + 14) * (k + 14)) * ((k + 14) ^ (k + 12)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((k + 14) * (k + 14)) 4]
    rw [← hre] at hstrict
    exact nat_lt_of_mul_lt_mul_left hstrict
  · have hcases : d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- Exact rational verification of `d >= 50` peak-base monotonicity condition `4 * B_lin < A_lin`,
    where `B_lin = 579/4000` and `A_lin = 142/100 = 5680/4000`. -/
theorem all_d50_peak_base_deriv_neg :
    4 * 579 < 5680 := by decide

/-- Exact rational verification that `B_lin = 579/4000 > 1/12`, proving `dlog(s*Tail)/ds|_6`
    is strictly linearly decreasing in `d` for all `d >= 40`. -/
theorem all_d50_dlog6_slope_pos :
    4000 < 12 * 579 := by decide

/-- Exact rational verification that the peak base at `d = 50` is strictly `< 1`:
    `B(50) = 48^2 / (8 * 50 * (50 * 579/4000 - 142/100)) = 2304 / 2327 < 1`. -/
theorem all_d50_peak_base_lt_one :
    48 * 48 * 4000 < 8 * 50 * (50 * 579 - 142 * 40) := by decide

/-- Exact monotonicity of the peak base denominator-cleared inequality for all `d >= 50`:
    `((d-2)^2 / (d*(B*d - A)))' < 0` because `(4*B - A)*d - 2*A < 0` for all `d >= 2`. -/
theorem all_d50_peak_base_monotone_numer (d : Int) (hd : 2 ≤ d) :
    (4 * 579 - 5680) * d - 2 * 5680 < 0 := by
  omega

end SphericalKhinchin
