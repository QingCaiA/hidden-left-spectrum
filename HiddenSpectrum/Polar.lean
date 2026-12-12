import HiddenSpectrum.Basic

/-! A null vector of a nonnegative real quadratic form annihilates its
polarization. The original bilinear form need not be symmetric. -/
namespace HiddenSpectrum

theorem polar_zero (B : Q → Q → ℝ)
    (hL : ∀ (x y z : Q) (t : ℝ), B (x + t • y) z = B x z + t * B y z)
    (hR : ∀ (x y z : Q) (t : ℝ), B x (y + t • z) = B x y + t * B x z)
    (hpos : ∀ x, 0 ≤ B x x) (y : Q) :
    B y y = 0 ↔ ∀ z : Q, B y z + B z y = 0 := by
  constructor
  · intro hy z
    -- The extra 1 makes the denominator positive even when z is also null.
    let t : ℝ := -(B y z + B z y) / (B z z + 1)
    have hd : 0 < B z z + 1 := by linarith [hpos z]
    have ht : t * (B z z + 1) = -(B y z + B z y) := div_mul_cancel₀ _ hd.ne'
    have h := hpos (y + t • z)
    rw [hL, hR, hR, hy] at h
    have hsq : t ^ 2 ≤ 0 := by
      linarith [congrArg (fun s : ℝ => t * s) ht]
    have hz : t = 0 := by nlinarith
    rw [hz, zero_mul] at ht
    linarith
  · intro h
    linarith [h y]

end HiddenSpectrum
