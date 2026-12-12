import HiddenSpectrum.Shift
import HiddenSpectrum.Polar
import HiddenSpectrum.Coordinates
import Mathlib.Data.Real.Sqrt

/-! The kernel of the symmetric part of the real bilinear form gives
the allowed directions at fixed real part and squared imaginary radius. -/
noncomputable section
namespace HiddenSpectrum
open Quaternion

theorem form_im (S : Slice) (y z : Q) : form S y z = form S y.im z.im := rfl

theorem form_nonneg {M : M3} (h : hermitian M) (x s : ℝ) (hs : 0 < s) (z : Q) :
    0 ≤ form (slice M x s) z z := by
  let S := slice M x s
  rw [form_im]
  by_cases hz : z.im = 0
  · rw [hz]
    have he : form S 0 0 = 0 := by simpa using (form_left S 0 0 0 1).symm
    exact he.ge
  have hp : 0 < normSq z.im := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hz).symm
  let t := Real.sqrt (s / normSq z.im)
  have ht : t^2 = s / normSq z.im := Real.sq_sqrt (div_pos hs hp).le
  have hv : (t • z.im).re = 0 := by rw [smul_re, im_re, smul_zero]
  have hw : normSq (t • z.im) = s := by
    rw [normSq_smul, ht, div_mul_cancel₀ _ hp.ne']
  have he := (sphere_test h x s (t • z.im) hv hw hs).1
  rw [form_scale, ht] at he
  exact nonneg_of_mul_nonneg_right he (div_pos hs hp)

/-- Three homogeneous real linear equations on the imaginary part of y. -/
def directions (M : M3) (x s : ℝ) (y : Q) : Prop := axes (form (slice M x s)) y

theorem directions_iff {M : M3} (h : hermitian M) (x s : ℝ) (y : Q)
    (hy : y.re = 0) (he : normSq y = s) (hs : 0 < s) :
    directions M x s y ↔ disc M ((x : Q) + y) = 0 := by
  let S := slice M x s
  exact ((axes_iff (form S) (form_left S) (form_right S) (form_im S) y).symm.trans
    (polar_zero (form S) (form_left S) (form_right S) (form_nonneg h x s hs) y).symm).trans
    (sphere_test h x s y hy he hs).2

/-- The answer on every sphere x + {y : Re y = 0, |y|² = s}.
The second linear system is excluded as a whole. -/
theorem hidden_sphere {M : M3} (h : hermitian M) (x s : ℝ) (y : Q)
    (hy : y.re = 0) (he : normSq y = s) (hs : 0 < s) :
    hidden M ((x : Q) + y) ↔ directions (conjM M) x s y ∧ ¬ directions M x s y := by
  have hn := on_sphere_nonreal x y hy (he.symm ▸ hs)
  rw [hidden_disc h hn, directions_iff (conj_hermitian h) x s y hy he hs,
      directions_iff h x s y hy he hs, ← disc_star (conj_hermitian h) hn]

theorem nonreal_iff (l : Q) : nonreal l ↔ 0 < normSq l.im := by
  constructor
  · intro h
    have hz : l.im ≠ 0 := by
      intro he
      apply h
      have e := re_add_im l
      rw [he, add_zero] at e
      exact e.symm
    exact lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hz).symm
  · intro hp
    simpa only [re_add_im] using on_sphere_nonreal l.re l.im (im_re l) hp

/-- Full quantified answer. Neither side assumes the candidate is nonreal. -/
theorem hidden_iff {M : M3} (h : hermitian M) (l : Q) :
    nonreal l ∧ hidden M l ↔
      0 < normSq l.im ∧ directions (conjM M) l.re (normSq l.im) l.im ∧
        ¬ directions M l.re (normSq l.im) l.im := by
  rw [nonreal_iff]
  exact and_congr_right fun hs => by
    simpa only [re_add_im] using hidden_sphere h l.re (normSq l.im) l.im (im_re l) rfl hs

theorem hidden_conjugate {M : M3} {l : Q} (h : hermitian M) (hn : nonreal l) :
    hidden M (star l) ↔ hidden M l := by
  rw [hidden_disc h (star_nonreal hn), hidden_disc h hn, star_star,
      ← disc_star (conj_hermitian h) hn]
  exact and_congr Iff.rfl (disc_star h hn).not.symm

end HiddenSpectrum
