import HiddenSpectrum.Basic

/-!
# The Moore determinant at a positive first pivot

We clear the positive real pivot instead of dividing by it. This keeps the
two-by-two Schur complement polynomial, including at zero second pivots.
-/

noncomputable section
namespace HiddenSpectrum
open Quaternion

private def kerTwo (q r : ℝ) (a : Q) : Prop :=
  ∃ y z : Q, (y ≠ 0 ∨ z ≠ 0) ∧ (q : Q) * y + a * z = 0 ∧
    star a * y + (r : Q) * z = 0

private def posTwo (q r : ℝ) (a : Q) : Prop :=
  ∀ y z : Q, 0 ≤ (star y * ((q : Q) * y + a * z) +
                   star z * (star a * y + (r : Q) * z)).re

private theorem cast_ne {q : ℝ} (hq : q ≠ 0) : (q : Q) ≠ 0 := by
  intro h
  exact hq (congrArg (fun a : Q => a.re) h)

private theorem neg_norm (a : Q) : star a * -a = -((normSq a : ℝ) : Q) :=
  (mul_neg (star a) a).trans (congrArg Neg.neg (star_mul_self a))

private theorem neg_norm' (a : Q) : -star a * a = -((normSq a : ℝ) : Q) :=
  (neg_mul (star a) a).trans (congrArg Neg.neg (star_mul_self a))

private theorem adjTwo (q r : ℝ) (a y z : Q) :
    (r : Q) * ((q : Q)*y + a*z) - a * (star a*y + (r : Q)*z) =
    ((q*r - normSq a : ℝ) : Q) * y := by
  rw [mul_add, mul_add, ← mul_assoc, coe_commutes r (q : Q), ← mul_assoc (r : Q),
      coe_commutes r a, mul_assoc a (r : Q), ← mul_assoc a (star a),
      self_mul_star, coe_sub, coe_mul, sub_mul, add_sub_add_right_eq_sub]

private theorem kerTwo_iff (q r : ℝ) (a : Q) :
    kerTwo q r a ↔ q*r - normSq a = 0 := by
  constructor
  · rintro ⟨y,z,hyz,h₁,h₂⟩
    by_contra h
    rcases hyz with hy | hz
    · apply mul_ne_zero (cast_ne h) hy
      rw [← adjTwo q r a y z, h₁, h₂, mul_zero, mul_zero, sub_self]
    · apply mul_ne_zero (cast_ne h) hz
      have e := adjTwo r q (star a) z y
      rw [star_star, normSq_star, mul_comm r q, add_comm _ (star a*y),
          add_comm (a*z), h₂, h₁, mul_zero, mul_zero, sub_self] at e
      exact e.symm
  · intro h
    by_cases hq : q = 0
    · subst q
      have ha : a = 0 := normSq_eq_zero.mp (by simpa using h)
      exact ⟨1,0,Or.inl one_ne_zero,by simp, by simp [ha]⟩
    refine ⟨-a, (q : Q), Or.inr (cast_ne hq), ?_, ?_⟩
    · rw [mul_neg, coe_commutes, neg_add_cancel]
    · rw [neg_norm, coe_commutes r, ← coe_mul, sub_eq_zero.mp h,
          neg_add_cancel]

private theorem posTwo_diag (q r : ℝ) (a : Q) (h : posTwo q r a) :
    0 ≤ q ∧ 0 ≤ r := by
  exact ⟨by simpa using h 1 0, by simpa using h 0 1⟩

private theorem posTwo_bound (q r : ℝ) (a : Q) (h : posTwo q r a) :
    0 ≤ q * (q*r - normSq a) := by
  have e := h (-a) (q : Q)
  rw [mul_neg, coe_commutes q, neg_add_cancel, mul_zero, zero_add, star_coe,
      neg_norm, coe_commutes r, ← coe_mul,
      add_comm, ← sub_eq_add_neg, ← coe_sub, ← coe_mul, coe_re] at e
  exact e

private theorem posTwo_det (q r : ℝ) (a : Q) (h : posTwo q r a) :
    0 ≤ q*r - normSq a := by
  obtain ⟨hq,hr⟩ := posTwo_diag q r a h
  rcases hq.eq_or_lt with hq | hq
  · subst q
    rcases hr.eq_or_lt with hr | hr
    · subst r
      have e := h (-a) 1
      simp only [coe_zero, zero_mul, zero_add, add_zero, mul_one, star_one, one_mul,
        star_neg, neg_mul, neg_norm, neg_zero, star_mul_self, neg_norm', add_re, neg_re, coe_re] at e
      rw [zero_mul]
      linarith
    · have k : posTwo r 0 (star a) := by
        intro y z
        rw [star_star, add_comm ((r : Q)*y), add_comm (a*y), add_comm]
        exact h z y
      have e := nonneg_of_mul_nonneg_right (posTwo_bound r 0 (star a) k) hr
      rw [normSq_star, mul_zero] at e
      rw [zero_mul]
      exact e
  exact nonneg_of_mul_nonneg_right (posTwo_bound q r a h) hq

private theorem re_swap (a b : Q) : (a*b).re = (b*a).re := by
  rw [mul_re, mul_re]
  ring

private theorem det_scale (p q r : ℝ) (b c a : Q) :
    (p*q - normSq b)*(p*r - normSq c) - normSq ((p : Q)*a - star b*c) =
    p * moore p q r b c a := by
  rw [moore, sub_eq_add_neg ((p : Q)*a), normSq_add, normSq_neg,
      map_mul, map_mul, normSq_coe, normSq_star, star_neg, star_mul, star_star,
      mul_neg, neg_re, mul_assoc, coe_mul_eq_smul, smul_re, smul_eq_mul,
      ← mul_assoc a (star c), re_swap _ b, ← mul_assoc b]
  ring



private theorem first_row (p : ℝ) (b c y z : Q) :
    (p : Q) * (-(b*y+c*z)) + b*((p : Q)*y) + c*((p : Q)*z) = 0 := by
  rw [mul_neg, mul_add, ← mul_assoc (p : Q) b, coe_commutes p b, mul_assoc,
      ← mul_assoc (p : Q) c, coe_commutes p c, mul_assoc, add_assoc, neg_add_cancel]

private theorem row_scale (p : ℝ) (u v w x y z : Q) :
    u*((p : Q)*x) + v*((p : Q)*y) + w*((p : Q)*z) =
    (p : Q)*(u*x+v*y+w*z) := by
  rw [mul_add, mul_add, ← mul_assoc (p : Q) u, coe_commutes p u, mul_assoc,
      ← mul_assoc (p : Q) v, coe_commutes p v, mul_assoc,
      ← mul_assoc (p : Q) w, coe_commutes p w, mul_assoc]

private theorem schur_row (p : ℝ) (u v w b c y z : Q) :
    u * (-(b*y+c*z)) + v*((p : Q)*y) + w*((p : Q)*z) =
    ((p : Q)*v - u*b)*y + ((p : Q)*w - u*c)*z := by
  rw [coe_commutes p v, coe_commutes p w, sub_mul, sub_mul, sub_add_sub_comm,
      mul_neg u (b*y+c*z), mul_add u, add_assoc, neg_add_eq_sub]
  simp only [mul_assoc]

private theorem schur_two (p q : ℝ) (b c a y z : Q) :
    star b * (-(b*y+c*z)) + (q : Q)*((p : Q)*y) + a*((p : Q)*z) =
    ((p*q - normSq b : ℝ) : Q)*y + ((p : Q)*a - star b*c)*z := by
  rw [schur_row, star_mul_self, coe_sub, coe_mul]

private theorem schur_three (p r : ℝ) (b c a y z : Q) :
    star c * (-(b*y+c*z)) + star a*((p : Q)*y) + (r : Q)*((p : Q)*z) =
    star ((p : Q)*a - star b*c)*y + ((p*r - normSq c : ℝ) : Q)*z := by
  rw [schur_row, star_mul_self, coe_sub, coe_mul, star_sub, star_mul, star_mul,
      star_star, star_coe, coe_commutes p (star a)]

private theorem schur_kernel (p q r : ℝ) (b c a : Q) (hp : 0 < p) :
    kernel (↑p) b c (star b) (↑q) a (star c) (star a) (↑r) ↔
    kerTwo (p*q - normSq b) (p*r - normSq c) ((p : Q)*a - star b*c) := by
  have hp' := cast_ne hp.ne'
  constructor
  · rintro ⟨x,y,z,h,h₁,h₂,h₃⟩
    rw [add_assoc] at h₁
    have hx := eq_neg_of_add_eq_zero_left h₁
    refine ⟨y,z,?_,?_,?_⟩
    · by_cases hy : y = 0
      · right
        intro hz
        subst y; subst z
        simp only [mul_zero,add_zero,mul_eq_zero,hp',false_or] at h₁
        simp [h₁] at h
      exact Or.inl hy
    · rw [← schur_two, ← hx, row_scale, h₂, mul_zero]
    · rw [← schur_three, ← hx, row_scale, h₃, mul_zero]
  · rintro ⟨y,z,h,h₁,h₂⟩
    refine ⟨-(b*y+c*z),(p : Q)*y,(p : Q)*z,
      Or.inr (h.imp (mul_ne_zero hp') (mul_ne_zero hp')),first_row p b c y z,?_,?_⟩
    · rw [schur_two]; exact h₁
    · rw [schur_three]; exact h₂

private theorem schur_pos (p q r : ℝ) (b c a : Q) (hp : 0 < p) (h : positive p q r b c a) :
    posTwo (p*q - normSq b) (p*r - normSq c) ((p : Q)*a - star b*c) := by
  intro y z
  have e := h (-(b*y+c*z)) ((p : Q)*y) ((p : Q)*z)
  rw [first_row, mul_zero, zero_add, schur_two, schur_three,
      star_mul (p : Q) y, star_mul (p : Q) z, star_coe,
      ← coe_commutes p (star y), ← coe_commutes p (star z),
      mul_assoc, mul_assoc (p : Q) (star z), ← mul_add,
      coe_mul_eq_smul, smul_re, smul_eq_mul] at e
  exact nonneg_of_mul_nonneg_right e hp

theorem moore_zero (p q r : ℝ) (b c a : Q) (hp : 0 < p) :
    kernel (↑p) b c (star b) (↑q) a (star c) (star a) (↑r) ↔
    moore p q r b c a = 0 := by
  rw [schur_kernel p q r b c a hp, kerTwo_iff, det_scale, mul_eq_zero, or_iff_right hp.ne']

theorem moore_nonneg (p q r : ℝ) (b c a : Q) (hp : 0 < p)
    (h : positive p q r b c a) : 0 ≤ moore p q r b c a := by
  have e := posTwo_det _ _ _ (schur_pos p q r b c a hp h)
  rw [det_scale] at e
  exact nonneg_of_mul_nonneg_right e hp

end HiddenSpectrum
