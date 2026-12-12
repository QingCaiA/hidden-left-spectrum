import HiddenSpectrum.Basic

/-! The right kernels of A and AᴴA agree, including rank-deficient cases. -/
noncomputable section
namespace HiddenSpectrum
open Quaternion

private theorem pair_self (p d e : Q) :
    pair p d e p d e = (colNorm p d e : Q) := by
  simp only [pair, colNorm, star_mul_self, coe_add]

private theorem pair_star (p d e b q f : Q) :
    star (pair p d e b q f) = pair b q f p d e := by
  simp only [pair, star_add, star_mul, star_star]

private theorem gram_rows (p b c d q a e f r x y z : Q) :
    let u := p*x + b*y + c*z
    let v := d*x + q*y + a*z
    let w := e*x + f*y + r*z
    (colNorm p d e : Q)*x + pair p d e b q f*y + pair p d e c a r*z = pair p d e u v w ∧
    star (pair p d e b q f)*x + (colNorm b q f : Q)*y + pair b q f c a r*z = pair b q f u v w ∧
    star (pair p d e c a r)*x + star (pair b q f c a r)*y + (colNorm c a r : Q)*z =
      pair c a r u v w := by
  simp only [← pair_self, pair_star]
  simp only [pair, add_mul, mul_add, mul_assoc]
  exact ⟨by abel, by abel, by abel⟩

private theorem gram_norm (p b c d q a e f r x y z : Q) :
    let u := p*x + b*y + c*z
    let v := d*x + q*y + a*z
    let w := e*x + f*y + r*z
    (star x * pair p d e u v w + star y * pair b q f u v w +
      star z * pair c a r u v w).re = colNorm u v w := by
  dsimp only
  conv_rhs => rw [← coe_re (colNorm _ _ _), ← pair_self]
  congr 1
  simp only [pair, star_add, star_mul, add_mul, mul_add, mul_assoc]
  abel

theorem gram_positive (p b c d q a e f r : Q) :
    positive (colNorm p d e) (colNorm b q f) (colNorm c a r)
      (pair p d e b q f) (pair p d e c a r) (pair b q f c a r) := by
  intro x y z
  obtain ⟨hx, hy, hz⟩ := gram_rows p b c d q a e f r x y z
  rw [hx, hy, hz, gram_norm]
  exact add_nonneg (add_nonneg normSq_nonneg normSq_nonneg) normSq_nonneg

theorem gram_kernel (p b c d q a e f r : Q) :
    kernel p b c d q a e f r ↔
    kernel (colNorm p d e : Q) (pair p d e b q f) (pair p d e c a r)
      (star (pair p d e b q f)) (colNorm b q f : Q) (pair b q f c a r)
      (star (pair p d e c a r)) (star (pair b q f c a r)) (colNorm c a r : Q) := by
  constructor
  · rintro ⟨x,y,z,hn,hx,hy,hz⟩
    refine ⟨x,y,z,hn,?_⟩
    obtain ⟨h₀,h₁,h₂⟩ := gram_rows p b c d q a e f r x y z
    rw [h₀, h₁, h₂, hx, hy, hz]
    simp [pair]
  · rintro ⟨x,y,z,hn,hx,hy,hz⟩
    refine ⟨x,y,z,hn,?_⟩
    obtain ⟨h₀,h₁,h₂⟩ := gram_rows p b c d q a e f r x y z
    rw [h₀] at hx
    rw [h₁] at hy
    rw [h₂] at hz
    have h := gram_norm p b c d q a e f r x y z
    dsimp only at h
    rw [hx, hy, hz, mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_re] at h
    unfold colNorm at h
    have hu : 0 ≤ normSq (p*x + b*y + c*z) := normSq_nonneg
    have hv : 0 ≤ normSq (d*x + q*y + a*z) := normSq_nonneg
    have hw : 0 ≤ normSq (e*x + f*y + r*z) := normSq_nonneg
    exact ⟨normSq_eq_zero.mp (by linarith), normSq_eq_zero.mp (by linarith),
      normSq_eq_zero.mp (by linarith)⟩

end HiddenSpectrum
