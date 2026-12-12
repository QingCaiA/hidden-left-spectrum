import HiddenSpectrum.Basic

/-!
The nonreal hidden spectrum of an axially symmetric four-parameter family.
The determinant splits into two nonnegative terms, one for the horizontal
components (i,j) and one for the k-axis.
-/
noncomputable section
namespace HiddenSpectrum
open Quaternion

/-- Rows are (d, −bk, aj), (bk, d, −ai), (−aj, ai, c). -/
noncomputable def family (a b c d : ℝ) : M3 := fun i j =>
  if i = 0 then
    if j = 0 then (d : Q) else if j = 1 then ⟨0,0,0,-b⟩ else ⟨0,0,a,0⟩
  else if i = 1 then
    if j = 0 then ⟨0,0,0,b⟩ else if j = 1 then (d : Q) else ⟨0,-a,0,0⟩
  else
    if j = 0 then ⟨0,0,-a,0⟩ else if j = 1 then ⟨0,a,0,0⟩ else (c : Q)

theorem family_hermitian (a b c d : ℝ) : hermitian (family a b c d) := by
  intro i j
  have cases3 : ∀ n : Fin 3, n = 0 ∨ n = 1 ∨ n = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;>
    ext <;> simp [family, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem family_conj (a b c d : ℝ) : conjM (family a b c d) = family (-a) (-b) c d := by
  funext i j
  have cases3 : ∀ n : Fin 3, n = 0 ∨ n = 1 ∨ n = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;>
    ext <;> simp [conjM, family, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private noncomputable def horiz (a b X Y s : ℝ) : ℝ :=
  let L := X^2 + s - b^2
  (L*Y - 2*a^2*(X-b))^2 + s*L^2

private noncomputable def axial (a b X Y s : ℝ) : ℝ :=
  ((X-b)^2 + s) * (((X+b)*Y + s - 2*a^2)^2 + s*(Y-X-b)^2)

set_option maxHeartbeats 4000000 in
private theorem interpolate (a b X Y u v r : ℝ) :
    let s := u^2 + v^2 + r^2
    s * gramDisc ⟨X,-u,-v,-r⟩ ⟨0,0,0,-b⟩ ⟨0,0,a,0⟩
        ⟨0,0,0,b⟩ ⟨X,-u,-v,-r⟩ ⟨0,-a,0,0⟩
        ⟨0,0,-a,0⟩ ⟨0,a,0,0⟩ ⟨Y,-u,-v,-r⟩ =
      (u^2 + v^2) * horiz a b X Y s + r^2 * axial a b X Y s := by
  simp [gramDisc, moore, colNorm, pair, horiz, axial, normSq_def',
    mul_re, mul_imI, mul_imJ, mul_imK]
  ring

private theorem disc_eq (a b c d : ℝ) (l : Q) :
    let s := l.imI^2 + l.imJ^2 + l.imK^2
    s * disc (family a b c d) l =
      (l.imI^2 + l.imJ^2) * horiz a b (d-l.re) (c-l.re) s +
         l.imK^2 * axial a b (d-l.re) (c-l.re) s := by
  have shift (t : ℝ) : (t : Q) - l = ⟨t-l.re,-l.imI,-l.imJ,-l.imK⟩ := by
    ext <;> simp
  simp [disc, family, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, shift]
  exact interpolate a b (d-l.re) (c-l.re) l.imI l.imJ l.imK

private theorem im_pos (l : Q) (hl : nonreal l) :
    0 < l.imI^2 + l.imJ^2 + l.imK^2 := by
  by_contra! he
  have hi : l.imI = 0 := by nlinarith [sq_nonneg l.imJ, sq_nonneg l.imK]
  have hj : l.imJ = 0 := by nlinarith [sq_nonneg l.imI, sq_nonneg l.imK]
  have hk : l.imK = 0 := by nlinarith [sq_nonneg l.imI, sq_nonneg l.imJ]
  apply hl
  ext <;> simp [hi, hj, hk]

private theorem horiz_pos {a b X Y s : ℝ} (ha : a ≠ 0) (hs : 0 < s) :
    0 < horiz a b X Y s := by
  unfold horiz
  dsimp only
  by_cases h : X^2 + s - b^2 = 0
  · have hx : X - b ≠ 0 := fun he => by
      rw [sub_eq_zero.mp he] at h
      linarith
    rw [h, zero_mul, zero_sub, neg_sq]
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha)) hx))
      (mul_nonneg hs.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hs (sq_pos_of_ne_zero h))

private theorem axial_nonneg {a b X Y s : ℝ} (hs : 0 < s) :
    0 ≤ axial a b X Y s :=
  mul_nonneg (add_nonneg (sq_nonneg _) hs.le)
    (add_nonneg (sq_nonneg _) (mul_nonneg hs.le (sq_nonneg _)))

private theorem axial_zero {a b X Y s : ℝ} (hs : 0 < s) :
    axial a b X Y s = 0 ↔ Y = X+b ∧ Y^2+s = 2*a^2 := by
  have h : 0 < (X-b)^2 + s := add_pos_of_nonneg_of_pos (sq_nonneg _) hs
  rw [axial, mul_eq_zero, or_iff_right h.ne',
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hs.le (sq_nonneg _)),
    mul_eq_zero, or_iff_right hs.ne']
  constructor
  · rintro ⟨he, hf⟩
    have hy : Y = X+b := by linarith [pow_eq_zero hf]
    refine ⟨hy, ?_⟩
    rw [← hy] at he
    linarith [pow_eq_zero he]
  · rintro ⟨hy, he⟩
    rw [← hy, ← he, ← sq, sub_self]
    have hf : Y-X-b = 0 := by linarith
    simp [hf]

/-- For nonzero a the ordinary nonreal spectrum lies on the k-axis slice.
The axial factor gives the exact circle and the necessary diagonal relation. -/
theorem family_ordinary_disc_iff (a b c d : ℝ) (l : Q) (ha : a ≠ 0) (hl : nonreal l) :
    disc (family a b c d) l = 0 ↔
    c = d+b ∧ l.imI = 0 ∧ l.imJ = 0 ∧ (c-l.re)^2 + l.imK^2 = 2*a^2 := by
  have hs := im_pos l hl
  have hp := horiz_pos (b := b) (X := d-l.re) (Y := c-l.re) ha hs
  have hz := axial_nonneg (a := a) (b := b) (X := d-l.re) (Y := c-l.re) hs
  have eq := disc_eq a b c d l
  dsimp only at eq
  rw [← mul_eq_zero_iff_left hs.ne', eq,
    add_eq_zero_iff_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hp.le)
      (mul_nonneg (sq_nonneg _) hz), mul_eq_zero, or_iff_left hp.ne',
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), mul_eq_zero, axial_zero hs]
  constructor
  · rintro ⟨⟨hu, hv⟩, hr | ⟨hy, hc⟩⟩
    · linarith
    · exact ⟨by linarith, pow_eq_zero hu, pow_eq_zero hv, by linarith⟩
  · rintro ⟨h, hu, hv, hr⟩
    exact ⟨⟨by simp [hu], by simp [hv]⟩, Or.inr ⟨by linarith, by simpa [hu, hv] using hr⟩⟩

private theorem disc_zero_a (b c d : ℝ) (l : Q) (hl : nonreal l) :
    disc (conjM (family 0 b c d)) (star l) = disc (family 0 b c d) l := by
  have e := disc_eq (-0) (-b) c d (star l)
  simp only [star_imI, star_imJ, star_imK, star_re, neg_sq] at e
  have hz (X Y s : ℝ) : axial (-0) (-b) X Y s = axial 0 b X Y s := by
    unfold axial
    ring
  have hh (X Y s : ℝ) : horiz (-0) (-b) X Y s = horiz 0 b X Y s := by
    simp [horiz]
  apply mul_left_cancel₀ (im_pos l hl).ne'
  rw [family_conj, e, disc_eq 0 b c d l, hh, hz]

private theorem nonreal_star (l : Q) (hl : nonreal l) : nonreal (star l) := by
  intro he
  apply hl
  simpa only [star_star, star_re, star_coe] using congrArg star he

/-- The full nonreal hidden-locus criterion for this family, including a=0 and b=0. -/
theorem family_disc_iff (a b c d : ℝ) (l : Q) :
    nonreal l ∧ disc (conjM (family a b c d)) (star l) = 0 ∧ disc (family a b c d) l ≠ 0 ↔
      b ≠ 0 ∧ c = d-b ∧ l.imI = 0 ∧ l.imJ = 0 ∧ l.imK ≠ 0 ∧
        (c-l.re)^2 + l.imK^2 = 2*a^2 := by
  constructor
  · rintro ⟨hl, ht, hm⟩
    have ha : a ≠ 0 := by
      intro h
      subst a
      exact hm ((disc_zero_a b c d l hl).symm.trans ht)
    rw [family_conj, family_ordinary_disc_iff _ _ _ _ _ (neg_ne_zero.mpr ha)
      (nonreal_star l hl)] at ht
    simp only [star_imI, star_imJ, star_re, star_imK, neg_eq_zero, neg_sq, ← sub_eq_add_neg] at ht
    obtain ⟨hc, hu, hv, he⟩ := ht
    refine ⟨?_, hc, hu, hv, ?_, he⟩
    · intro h
      exact hm ((family_ordinary_disc_iff a b c d l ha hl).mpr ⟨by linarith, hu, hv, he⟩)
    · intro hr
      exact hl (by ext <;> simp [hu, hv, hr])
  · rintro ⟨hb, hc, hu, hv, hr, he⟩
    have hl : nonreal l := fun h => hr (by simpa using congrArg (fun q : Q => q.imK) h)
    have ha : a ≠ 0 := by
      intro h
      rw [h] at he
      nlinarith [sq_nonneg (c-l.re), sq_pos_of_ne_zero hr]
    refine ⟨hl, ?_, ?_⟩
    · rw [family_conj, family_ordinary_disc_iff _ _ _ _ _ (neg_ne_zero.mpr ha)
        (nonreal_star l hl)]
      simpa only [star_imI, star_imJ, star_re, star_imK, neg_eq_zero, neg_sq, ← sub_eq_add_neg]
        using And.intro hc (And.intro hu (And.intro hv he))
    · intro h
      have h' := ((family_ordinary_disc_iff a b c d l ha hl).mp h).1
      exact hb (by linarith)

/-! Rational parametrization, with t ≥ 3 to stay off the real axis. -/
private noncomputable def uCoord (t : ℝ) := (t^2 - 1 + 2*t) / (t^2 + 1)
private noncomputable def kCoord (t : ℝ) := (t^2 - 1 - 2*t) / (t^2 + 1)

private theorem circle_coords (t : ℝ) (ht : 3 ≤ t) :
    uCoord t ^ 2 + kCoord t ^ 2 = 2 ∧ kCoord t ≠ 0 ∧
    2 - uCoord t - kCoord t ≠ 0 ∧
    t * (2 - uCoord t - kCoord t) = uCoord t - kCoord t := by
  have h : t^2 + 1 ≠ 0 := by nlinarith [sq_nonneg t]
  have hu : uCoord t * (t^2+1) = t^2 - 1 + 2*t := div_mul_cancel₀ _ h
  have hk : kCoord t * (t^2+1) = t^2 - 1 - 2*t := div_mul_cancel₀ _ h
  have hd : (2 - uCoord t - kCoord t) * (t^2+1) = 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 h)
    rw [add_mul, ← mul_pow, ← mul_pow, hu, hk]
    ring
  · intro he
    rw [he] at hk
    nlinarith
  · intro he
    rw [he, zero_mul] at hd
    norm_num at hd
  · apply mul_right_cancel₀ h
    rw [mul_assoc, hd, sub_mul, hu, hk]
    ring

/-- Every nondegenerate member satisfying the diagonal relation admits an
explicit injection of the natural numbers into its nonreal hidden locus. -/
theorem family_infinite (a b d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : ℕ → Q, Function.Injective f ∧ ∀ n, nonreal (f n) ∧
      disc (conjM (family a b (d-b) d)) (star (f n)) = 0 ∧
      disc (family a b (d-b) d) (f n) ≠ 0 := by
  let t (n : ℕ) := (n : ℝ) + 3
  have ht (n : ℕ) : 3 ≤ t n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  let f (n : ℕ) : Q := ⟨d-b-a*uCoord (t n), 0, 0, a*kCoord (t n)⟩
  refine ⟨f, ?_, ?_⟩
  · intro m n h
    have hre : d-b-a*uCoord (t m) = d-b-a*uCoord (t n) := congrArg (fun q : Q => q.re) h
    have hu : uCoord (t m) = uCoord (t n) := mul_left_cancel₀ ha (by linarith)
    have hk : kCoord (t m) = kCoord (t n) :=
      mul_left_cancel₀ ha (congrArg (fun q : Q => q.imK) h)
    have hm := (circle_coords _ (ht m)).2.2.2
    obtain ⟨hn, hne⟩ := (circle_coords _ (ht n)).2.2
    rw [hu, hk, ← hne] at hm
    have he : t m = t n := mul_right_cancel₀ hn hm
    exact Nat.cast_injective (R := ℝ) (add_right_cancel he)
  · intro n
    obtain ⟨he, hk, _⟩ := circle_coords _ (ht n)
    apply (family_disc_iff _ _ _ _ _).mpr
    refine ⟨hb, rfl, rfl, rfl, mul_ne_zero ha hk, ?_⟩
    change (d-b-(d-b-a*uCoord (t n)))^2 + (a*kCoord (t n))^2 = 2*a^2
    rw [sub_sub_cancel, mul_pow, mul_pow, ← mul_add, he, mul_comm]

end HiddenSpectrum
