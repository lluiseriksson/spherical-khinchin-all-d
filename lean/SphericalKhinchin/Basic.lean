namespace SphericalKhinchin

/-- Nonnegativity of every integer square (pure `Init`, zero extra axioms). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hneg]
    exact Int.mul_nonneg (by omega) (by omega)

/-- Quadratic-shift inequality over integers: `2 * u0 * u - u0^2 <= u^2`.
    This algebraic identity underlies the closed-form Laplace bound on the
    main Rayleigh integral `exp(-u - alpha * u^2) <= exp(alpha * u0^2 - (1 + 2*alpha*u0)*u)`. -/
theorem quad_shift_int (u u0 : Int) : 2 * u0 * u - u0 * u0 ≤ u * u := by
  have hsq : 0 ≤ (u - u0) * (u - u0) := int_sq_nonneg (u - u0)
  have hexp : (u - u0) * (u - u0) = u * u - u * u0 - u0 * u + u0 * u0 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hcomm : u * u0 = u0 * u := Int.mul_comm u u0
  have h2 : 2 * u0 * u = u0 * u + u0 * u := by
    rw [Int.mul_assoc]
    omega
  omega

/-- Cleared-denominator quadratic-shift inequality for positive scaling `c >= 0`. -/
theorem quad_shift_scaled (c u u0 : Int) (hc : 0 ≤ c) :
    c * (2 * u0 * u - u0 * u0) ≤ c * (u * u) :=
  Int.mul_le_mul_of_nonneg_left (quad_shift_int u u0) hc

/-- Reflected Nazarov-Podkorytov envelope `Phi` for a convex function `phi`. -/
def reflectedEnvelope (phi : Int → Int) (L x : Int) : Int :=
  if x ≤ L then 2 * phi L - phi (2 * L - x) else phi x

theorem reflected_envelope_le (phi : Int → Int) (L : Int)
    (hconv : ∀ x, x ≤ L → 2 * phi L ≤ phi x + phi (2 * L - x))
    (x : Int) : reflectedEnvelope phi L x ≤ phi x := by
  unfold reflectedEnvelope
  split
  · rename_i hx
    have h := hconv x hx
    omega
  · exact Int.le_refl _

/-- Extended concavity of the reflected Nazarov-Podkorytov envelope `Phi`:
    for all `a, b >= 0` with `a + b = 2 * m` and `m <= L`,
    `Phi(a) + Phi(b) <= 2 * Phi(m)`. -/
theorem extended_concavity_symmetric (phi : Int → Int) (L : Int)
    (hmid : ∀ u v m, 0 ≤ u → 0 ≤ v → u + v = 2 * m → 2 * phi m ≤ phi u + phi v)
    (hmaj : ∀ x1 x2 y1 y2, L ≤ x1 → x1 ≤ y1 → y1 ≤ y2 → y2 ≤ x2 →
      x1 + x2 = y1 + y2 → phi y1 + phi y2 ≤ phi x1 + phi x2)
    (a b m : Int) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b = 2 * m) (hm : m ≤ L) :
    reflectedEnvelope phi L a + reflectedEnvelope phi L b ≤ 2 * reflectedEnvelope phi L m := by
  unfold reflectedEnvelope
  have hifm : (if m ≤ L then 2 * phi L - phi (2 * L - m) else phi m) = 2 * phi L - phi (2 * L - m) := by
    split
    · rfl
    · omega
  rw [hifm]
  split
  · rename_i haL
    split
    · rename_i hbL
      have h1 := hmid (2 * L - a) (2 * L - b) (2 * L - m) (by omega) (by omega) (by omega)
      omega
    · rename_i hbL
      have h_ord1 : b ≤ 2 * L - m ∨ 2 * L - m ≤ b := Int.le_total b (2 * L - m)
      have hstep1 : phi b + phi (2 * L - m) ≤ phi L + phi (b + L - m) := by
        cases h_ord1 with
        | inl hbm =>
          exact hmaj L (b + L - m) b (2 * L - m) (Int.le_refl L) (by omega) hbm (by omega) (by omega)
        | inr hmb =>
          have h := hmaj L (b + L - m) (2 * L - m) b (Int.le_refl L) (by omega) hmb (by omega) (by omega)
          omega
      have hstep2 : phi (2 * L - m) + phi (b + L - m) ≤ phi L + phi (2 * L - a) :=
        hmaj L (2 * L - a) (2 * L - m) (b + L - m) (Int.le_refl L) (by omega) (by omega) (by omega) (by omega)
      omega
  · rename_i haL
    split
    · rename_i hbL
      have h_ord1 : a ≤ 2 * L - m ∨ 2 * L - m ≤ a := Int.le_total a (2 * L - m)
      have hstep1 : phi a + phi (2 * L - m) ≤ phi L + phi (a + L - m) := by
        cases h_ord1 with
        | inl ham =>
          exact hmaj L (a + L - m) a (2 * L - m) (Int.le_refl L) (by omega) ham (by omega) (by omega)
        | inr hma =>
          have h := hmaj L (a + L - m) (2 * L - m) a (Int.le_refl L) (by omega) hma (by omega) (by omega)
          omega
      have hstep2 : phi (2 * L - m) + phi (a + L - m) ≤ phi L + phi (2 * L - b) :=
        hmaj L (2 * L - b) (2 * L - m) (a + L - m) (Int.le_refl L) (by omega) (by omega) (by omega) (by omega)
      omega
    · rename_i hbL
      omega

end SphericalKhinchin
