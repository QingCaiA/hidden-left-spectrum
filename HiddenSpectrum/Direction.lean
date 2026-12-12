import HiddenSpectrum.Basic

/-! A fixed real part and squared imaginary radius give one bilinear form.
Only the even part of a cubic in the commutator is needed. -/
noncomputable section
namespace HiddenSpectrum
open Quaternion

structure Slice where
  s : ℝ
  p : ℝ
  q : ℝ
  r : ℝ
  B : Q
  C : Q
  A : Q
  b : Q
  c : Q
  a : Q

/-- Fixed part of the Gram matrix, then the three upper entries of M. -/
noncomputable def slice (M : M3) (x s : ℝ) : Slice :=
  let p := M 0 0 - (x : Q)
  let q := M 1 1 - (x : Q)
  let r := M 2 2 - (x : Q)
  let b := M 0 1
  let c := M 0 2
  let a := M 1 2
  let d := M 1 0
  let e := M 2 0
  let f := M 2 1
  ⟨s, colNorm p d e + s, colNorm b q f + s, colNorm c a r + s,
    pair p d e b q f, pair p d e c a r, pair b q f c a r, b, c, a⟩

noncomputable def flux (y b : Q) : Q := y*b - b*y

noncomputable def tilted (S : Slice) (y : Q) : ℝ :=
  moore S.p S.q S.r (S.B + flux y S.b) (S.C + flux y S.c) (S.A + flux y S.a)

noncomputable def dotQ (u v : Q) : ℝ := (star u * v).re

noncomputable def form (S : Slice) (y z : Q) : ℝ :=
  let u := y.im
  let v := z.im
  dotQ u v * moore S.p S.q S.r S.B S.C S.A + S.s *
    (-(S.p * dotQ (flux u S.a) (flux v S.a)) -
       S.q * dotQ (flux u S.c) (flux v S.c) -
       S.r * dotQ (flux u S.b) (flux v S.b) +
      2 * ((flux u S.b * flux v S.a * star S.C).re +
           (flux u S.b * S.A * star (flux v S.c)).re +
           (S.B * flux u S.a * star (flux v S.c)).re))

private theorem qsmul_l (t : ℝ) (u v : Q) : (t • u)*v = t • (u*v) :=
  Algebra.smul_mul_assoc t u v

private theorem qsmul_r (t : ℝ) (u v : Q) : u*(t • v) = t • (u*v) :=
  Algebra.mul_smul_comm t u v

private theorem qneg_l (u v : Q) : (-u)*v = -(u*v) := neg_mul u v
private theorem qneg_r (u v : Q) : u*(-v) = -(u*v) := mul_neg u v
private theorem qneg_re (u : Q) : (-u).re = -u.re := rfl
private theorem qsmul_re (t : ℝ) (u : Q) : (t • u).re = t * u.re := rfl

private theorem flux_lin (x y b : Q) (t : ℝ) :
    flux (x + t • y) b = flux x b + t • flux y b := by
  simp only [flux, add_mul, mul_add, qsmul_l, qsmul_r, smul_sub]
  abel

theorem form_left (S : Slice) (x y z : Q) (t : ℝ) :
    form S (x + t • y) z = form S x z + t * form S y z := by
  simp only [form, dotQ, add_im, smul_im, flux_lin, star_add, Quaternion.star_smul,
    add_mul, mul_add, qsmul_l, qsmul_r, add_re, qsmul_re]
  ring

theorem form_right (S : Slice) (x y z : Q) (t : ℝ) :
    form S x (y + t • z) = form S x y + t * form S x z := by
  simp only [form, dotQ, add_im, smul_im, flux_lin, star_add, Quaternion.star_smul,
    mul_add, add_mul, qsmul_l, qsmul_r, add_re, qsmul_re]
  ring

theorem form_scale (S : Slice) (y : Q) (t : ℝ) :
    form S (t • y) (t • y) = t^2 * form S y y := by
  have h₁ := form_left S 0 y (t • y) t
  have h₂ := form_right S y 0 y t
  have h₃ : ∀ z : Q, form S 0 z = 0 := by
    intro z
    simpa using (form_left S 0 0 z 1).symm
  have h₄ : form S y 0 = 0 := by
    simpa using (form_right S y 0 0 1).symm
  rw [zero_add, h₃, zero_add] at h₁
  rw [zero_add, h₄, zero_add] at h₂
  rw [h₁, h₂]
  ring

private theorem dot_self (x : Q) : dotQ x x = normSq x := by
  rw [dotQ, star_mul_self, coe_re]

private theorem flux_neg (y b : Q) : flux (-y) b = -flux y b := by
  simp only [flux, qneg_l, qneg_r]
  abel

/-- Homogenized even part on the sphere. No assertion of evenness is needed. -/
theorem form_even (S : Slice) (y : Q) (hy : y.re = 0) (hs : normSq y = S.s) :
    2 * form S y y = S.s * (tilted S y + tilted S (-y)) := by
  have him : y.im = y := by
    have h := re_add_im y
    rw [hy, coe_zero, zero_add] at h
    exact h
  simp only [form, him, dot_self, tilted, flux_neg, moore, normSq_add, normSq_neg,
    star_add, star_neg, add_mul, mul_add, qneg_l, qneg_r, neg_neg, add_re, qneg_re, hs]
  ring

end HiddenSpectrum
