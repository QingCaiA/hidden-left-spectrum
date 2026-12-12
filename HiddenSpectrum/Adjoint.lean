import HiddenSpectrum.Basic

/-! Right singularity under conjugate transposition, by division-ring elimination. -/
noncomputable section
namespace HiddenSpectrum

private def kernel₂ (p b c d : Q) : Prop :=
  ∃ x y : Q, (x ≠ 0 ∨ y ≠ 0) ∧ p*x + b*y = 0 ∧ c*x + d*y = 0

private lemma times_neg (a b : Q) : a * -b = -(a*b) := mul_neg a b

private lemma minus_times (a b c : Q) : (a-b) * c = a*c - b*c := sub_mul a b c

private lemma star_zero_iff (a : Q) : star a = 0 ↔ a = 0 := star_eq_zero (x := a)

private lemma solve_first {p x v : Q} (hp : p ≠ 0) (h : p*x + v = 0) :
    x = -(p⁻¹ * v) := by
  rw [← mul_neg, ← eq_neg_of_add_eq_zero_left h, inv_mul_cancel_left₀ hp]

private lemma kernel₂_pivot (p b c d : Q) (hp : p ≠ 0) :
    kernel₂ p b c d ↔ d - c * p⁻¹ * b = 0 := by
  constructor
  · rintro ⟨x, y, hn, h₁, h₂⟩
    have hx := solve_first hp h₁
    have hy : y ≠ 0 := by
      intro he
      simp [hx, he] at hn
    have h : (d - c * p⁻¹ * b) * y = 0 := by
      rw [hx] at h₂
      rw [times_neg, add_comm] at h₂
      rw [minus_times, sub_eq_add_neg, mul_assoc, mul_assoc]
      exact h₂
    exact (mul_eq_zero.mp h).resolve_right hy
  · intro h
    refine ⟨-(p⁻¹ * b), 1, .inr one_ne_zero, ?_, ?_⟩
    · rw [times_neg, mul_inv_cancel_left₀ hp, mul_one, neg_add_cancel]
    · rw [mul_one, times_neg, ← mul_assoc, add_comm, ← sub_eq_add_neg]
      exact h

private lemma kernel₂_zero (b c d : Q) :
    kernel₂ 0 b c d ↔ b = 0 ∨ c = 0 := by
  constructor
  · rintro ⟨x, y, hn, h₁, h₂⟩
    rw [zero_mul, zero_add] at h₁
    rcases mul_eq_zero.mp h₁ with hb | hy
    · exact .inl hb
    · rw [hy, mul_zero, add_zero] at h₂
      exact .inr ((mul_eq_zero.mp h₂).resolve_right (hn.resolve_right (not_not.mpr hy)))
  · intro h
    by_cases hc : c = 0
    · exact ⟨1, 0, .inl one_ne_zero, by simp, by simp [hc]⟩
    · refine ⟨-(c⁻¹ * d), 1, .inr one_ne_zero, by simp [h.resolve_right hc], ?_⟩
      rw [times_neg, mul_inv_cancel_left₀ hc, mul_one, neg_add_cancel]

private lemma kernel₂_adjoint (p b c d : Q) :
    kernel₂ p b c d ↔ kernel₂ (star p) (star c) (star b) (star d) := by
  by_cases hp : p = 0
  · subst p
    rw [star_zero, kernel₂_zero, kernel₂_zero, star_zero_iff, star_zero_iff, or_comm]
  · rw [kernel₂_pivot p b c d hp, kernel₂_pivot _ _ _ _ (star_ne_zero.mpr hp),
      ← star_eq_zero (x := d - c * p⁻¹ * b), star_sub, star_mul, star_mul, star_inv₀, mul_assoc]

private lemma eliminate_row (p b c d q a y z : Q) :
    d * (-(p⁻¹ * (b*y + c*z))) + q*y + a*z =
      (q - d*p⁻¹*b)*y + (a - d*p⁻¹*c)*z := by
  rw [minus_times, minus_times]
  simp only [times_neg, sub_eq_add_neg, mul_add, neg_add, mul_assoc]
  ac_rfl

private lemma kernel_pivot (p b c d q a e f r : Q) (hp : p ≠ 0) :
    kernel p b c d q a e f r ↔
      kernel₂ (q - d*p⁻¹*b) (a - d*p⁻¹*c) (f - e*p⁻¹*b) (r - e*p⁻¹*c) := by
  constructor
  · rintro ⟨x, y, z, hn, h₁, h₂, h₃⟩
    rw [add_assoc] at h₁
    have hx := solve_first hp h₁
    rw [hx, eliminate_row] at h₂ h₃
    refine ⟨y, z, ?_, h₂, h₃⟩
    by_cases hy : y = 0
    · right
      intro hz
      simp [hx, hy, hz] at hn
    · exact .inl hy
  · rintro ⟨y, z, hn, h₂, h₃⟩
    refine ⟨-(p⁻¹ * (b*y + c*z)), y, z, .inr hn, ?_, ?_, ?_⟩
    · rw [times_neg, mul_inv_cancel_left₀ hp, add_assoc, neg_add_cancel]
    · rw [eliminate_row]
      exact h₂
    · rw [eliminate_row]
      exact h₃

/-- A nonzero first pivot lets us compare the two right kernels through
the adjoint Schur complements, including the case of a zero second pivot. -/
theorem kernel_adjoint (p b c d q a e f r : Q) (hp : p ≠ 0) :
    kernel p b c d q a e f r ↔
      kernel (star p) (star d) (star e) (star b) (star q) (star f)
        (star c) (star a) (star r) := by
  rw [kernel_pivot p b c d q a e f r hp,
      kernel_pivot _ _ _ _ _ _ _ _ _ (star_ne_zero.mpr hp), kernel₂_adjoint]
  simp only [star_sub, star_mul, star_inv₀, mul_assoc]

end HiddenSpectrum
