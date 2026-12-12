import HiddenSpectrum.Octonions
import HiddenSpectrum.Adjoint
import HiddenSpectrum.Gram
import HiddenSpectrum.Moore

/-! A real polynomial test for the original hidden left eigenvalue problem. -/
noncomputable section
namespace HiddenSpectrum
open Quaternion

theorem conj_hermitian {M : M3} (h : hermitian M) : hermitian (conjM M) :=
  fun i j => congrArg star (h i j)

theorem star_nonreal {l : Q} (h : nonreal l) : nonreal (star l) := by
  intro he
  apply h
  simpa only [star_star, star_coe, star_re] using congrArg star he

theorem pivot {M : M3} {l : Q} (h : hermitian M) (hn : nonreal l) : M 0 0 - l ≠ 0 := by
  intro e
  apply hn
  apply Quaternion.star_eq_self.mp
  rw [← sub_eq_zero.mp e, h 0 0]

private theorem col_pos {p : Q} (d e : Q) (hp : p ≠ 0) : 0 < colNorm p d e :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (lt_of_le_of_ne normSq_nonneg
      (normSq_ne_zero.mpr hp).symm) normSq_nonneg) normSq_nonneg

theorem disc_nonneg {M : M3} {l : Q} (h : hermitian M) (hn : nonreal l) : 0 ≤ disc M l :=
  moore_nonneg _ _ _ _ _ _ (col_pos _ _ (pivot h hn)) (gram_positive _ _ _ _ _ _ _ _ _)

theorem left_disc {M : M3} {l : Q} (h : hermitian M) (hn : nonreal l) :
    leftH M l ↔ disc M l = 0 := by
  rw [leftH_iff, shiftedKernel, gram_kernel]
  exact moore_zero _ _ _ _ _ _ (col_pos _ _ (pivot h hn))

/-- For a Hermitian matrix, conjugating the scalar exchanges adjoint shifts. -/
theorem disc_star {M : M3} {l : Q} (h : hermitian M) (hn : nonreal l) :
    disc M l = 0 ↔ disc M (star l) = 0 := by
  rw [← left_disc h hn, ← left_disc h (star_nonreal hn), leftH_iff, leftH_iff,
    shiftedKernel, shiftedKernel, kernel_adjoint _ _ _ _ _ _ _ _ _ (pivot h hn)]
  unfold hermitian at h
  simp only [star_sub, h]

/-- No spectral test is left on the right-hand side. -/
theorem hidden_disc {M : M3} {l : Q} (h : hermitian M) (hn : nonreal l) :
    hidden M l ↔ disc (conjM M) (star l) = 0 ∧ disc M l ≠ 0 := by
  rw [hidden_split, left_disc (conj_hermitian h) (star_nonreal hn), left_disc h hn]

theorem full_disc {M : M3} (h : hermitian M) (l : Q) :
    nonreal l ∧ hidden M l ↔
      nonreal l ∧ disc (conjM M) (star l) = 0 ∧ disc M l ≠ 0 := by
  exact and_congr_right fun hn => hidden_disc h hn

end HiddenSpectrum
