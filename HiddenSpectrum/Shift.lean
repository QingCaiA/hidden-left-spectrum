import HiddenSpectrum.Direction
import HiddenSpectrum.Criterion

/-! Relate the even polynomial to opposite shifts on one sphere. -/
noncomputable section
namespace HiddenSpectrum
open Quaternion

private theorem offset_norm (p y : Q) (hp : star p = p) (hy : y.re = 0) :
    normSq (p - y) = normSq p + normSq y := by
  have he := Quaternion.star_eq_self.mp hp
  rw [sub_eq_add_neg, normSq_add, normSq_neg, star_neg, Quaternion.star_eq_neg.mpr hy, neg_neg]
  have h : (p*y).re = 0 := by
    rw [he, coe_mul_eq_smul, smul_re, hy, smul_zero]
  rw [h, mul_zero, add_zero]

theorem disc_tilted {M : M3} (h : hermitian M) (x s : ℝ) (y : Q)
    (hy : y.re = 0) (hs : normSq y = s) :
    disc M ((x : Q) + y) = tilted (slice M x s) y := by
  have hp (i : Fin 3) : star (M i i - (x : Q)) = M i i - (x : Q) := by
    rw [star_sub, h i i, star_coe]
  simp only [disc, gramDisc, tilted, slice, colNorm, ← sub_sub,
    offset_norm _ _ (hp _) hy, hs]
  congr 1
  · ring
  · ring
  · ring
  · simp only [pair, flux, star_sub, Quaternion.star_eq_neg.mpr hy, h 0 1,
      sub_neg_eq_add, add_mul, mul_sub]
    abel
  · simp only [pair, flux, star_sub, Quaternion.star_eq_neg.mpr hy, h 0 2,
      sub_neg_eq_add, add_mul, mul_sub]
    abel
  · simp only [pair, flux, star_sub, Quaternion.star_eq_neg.mpr hy, h 1 2,
      sub_neg_eq_add, add_mul, mul_sub]
    abel

theorem on_sphere_nonreal (x : ℝ) (y : Q) (hy : y.re = 0) (hn : 0 < normSq y) :
    nonreal ((x : Q) + y) := by
  intro he
  rw [add_re, coe_re, hy, add_zero] at he
  have hz := add_left_cancel (he.trans (add_zero (x : Q)).symm)
  exact (normSq_ne_zero.mp hn.ne') hz

theorem sphere_eval {M : M3} (h : hermitian M) (x s : ℝ) (y : Q)
    (hy : y.re = 0) (hs : normSq y = s) :
    2 * form (slice M x s) y y =
      s * (disc M ((x : Q) + y) + disc M (star ((x : Q) + y))) := by
  rw [form_even _ y hy hs, star_add, star_coe, Quaternion.star_eq_neg.mpr hy,
    disc_tilted h x s y hy hs, disc_tilted h x s (-y) (by simp [hy]) (by rw [normSq_neg, hs])]
  rfl

theorem sphere_test {M : M3} (h : hermitian M) (x s : ℝ) (y : Q)
    (hy : y.re = 0) (hs : normSq y = s) (hpos : 0 < s) :
    0 ≤ form (slice M x s) y y ∧
      (form (slice M x s) y y = 0 ↔ disc M ((x : Q) + y) = 0) := by
  have hn := on_sphere_nonreal x y hy (hs.symm ▸ hpos)
  have h₁ := disc_nonneg h hn
  have h₂ := disc_nonneg h (star_nonreal hn)
  have he := sphere_eval h x s y hy hs
  constructor
  · have hm := mul_nonneg hpos.le (add_nonneg h₁ h₂)
    linarith only [he, hm]
  · constructor
    · intro hz
      rw [hz, mul_zero, eq_comm, mul_eq_zero, or_iff_right hpos.ne'] at he
      linarith only [he, h₁, h₂]
    · intro hz
      rw [hz, (disc_star h hn).mp hz, add_zero, mul_zero] at he
      linarith only [he]

end HiddenSpectrum
