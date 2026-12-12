import HiddenSpectrum.Coordinates
import Mathlib.Data.Real.Sqrt

/-!
Two non-antipodal points on a sphere, lying in one kernel and outside
another, generate infinitely many such directions. At most one slope
in the pencil y + t z can belong to the excluded kernel.
-/
noncomputable section
namespace HiddenSpectrum
open Quaternion

private theorem axes_scale (B : Q → Q → ℝ)
    (hL : ∀ (x y z : Q) (t : ℝ), B (x + t • y) z = B x z + t * B y z)
    (hR : ∀ (x y z : Q) (t : ℝ), B x (y + t • z) = B x y + t * B x z)
    (y : Q) (t : ℝ) (ht : t ≠ 0) : axes B (t • y) ↔ axes B y := by
  have h (w : Q) : B (t • y) w + B w (t • y) = 0 ↔ B y w + B w y = 0 := by
    have h₁ : B 0 w = 0 := by simpa using (hL 0 0 w 1).symm
    have h₂ : B w 0 = 0 := by simpa using (hR w 0 0 1).symm
    have hl : B (t • y) w = t * B y w := by simpa [h₁] using hL 0 y w t
    have hr : B w (t • y) = t * B w y := by simpa [h₂] using hR w 0 y t
    rw [hl, hr, ← mul_add, mul_eq_zero, or_iff_right ht]
  simp only [axes, h]

private theorem axes_line (B : Q → Q → ℝ)
    (hL : ∀ (x y z : Q) (t : ℝ), B (x + t • y) z = B x z + t * B y z)
    (hR : ∀ (x y z : Q) (t : ℝ), B x (y + t • z) = B x y + t * B x z)
    (y z : Q) (t : ℝ) (hy : axes B y) (hz : axes B z) : axes B (y + t • z) := by
  have h (w : Q) (ha : B y w + B w y = 0) (hb : B z w + B w z = 0) :
      B (y + t • z) w + B w (y + t • z) = 0 := by
    rw [hL, hR]
    linarith [congrArg (fun x : ℝ => t * x) hb]
  exact ⟨h _ hy.1 hz.1, h _ hy.2.1 hz.2.1, h _ hy.2.2 hz.2.2⟩

private theorem slopes (C : Q → Q → ℝ)
    (hL : ∀ (x y z : Q) (t : ℝ), C (x + t • y) z = C x z + t * C y z)
    (hR : ∀ (x y z : Q) (t : ℝ), C x (y + t • z) = C x y + t * C x z)
    (y z : Q) (hz : ¬ axes C z) :
    ∃ f : ℕ → ℝ, Function.Injective f ∧ ∀ n, ¬ axes C (y + f n • z) := by
  by_cases h : ∃ t : ℝ, axes C (y + t • z)
  · obtain ⟨t, ht⟩ := h
    refine ⟨fun n => (n : ℝ) + 1 + t, ?_, ?_⟩
    · intro m n he
      exact Nat.cast_injective (R := ℝ) (add_right_cancel (add_right_cancel he))
    · intro n hn
      have hp : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      apply hz
      apply (axes_scale C hL hR _ _ hp.ne').mp
      have hd := axes_line C hL hR _ _ (-1) hn ht
      convert hd using 1
      ext <;> simp [smul_eq_mul] <;> ring
  · exact ⟨fun n => n, Nat.cast_injective, fun n hn => h ⟨n, hn⟩⟩

private theorem independent (y z : Q) (he : normSq y = normSq z)
    (hp : 0 < normSq y) (hne : y ≠ z) (hneg : y ≠ -z) (a b : ℝ)
    (h : a • y = b • z) : a = 0 ∧ b = 0 := by
  have hs := congrArg (fun q : Q => normSq q) h
  dsimp only at hs
  rw [normSq_smul, normSq_smul, ← he] at hs
  have hs' : a^2 = b^2 := mul_right_cancel₀ hp.ne' hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with ha | ha
  · rw [ha] at h
    have hb : b = 0 := by
      by_contra hb
      exact hne ((smul_right_injective _ hb) h)
    exact ⟨ha.trans hb, hb⟩
  · rw [ha] at h
    have hb : b = 0 := by
      by_contra hb
      apply hneg
      apply smul_right_injective _ hb
      calc
        b • y = -((-b) • y) := by ext <;> simp [smul_eq_mul]
        _ = b • (-z) := by rw [h]; ext <;> simp [smul_eq_mul]
    exact ⟨by rw [ha, hb, neg_zero], hb⟩

/-- Two distinct, non-antipodal surviving directions force infinitely many. -/
theorem orbit_infinite (B C : Q → Q → ℝ)
    (hBL : ∀ (x y z : Q) (t : ℝ), B (x + t • y) z = B x z + t * B y z)
    (hBR : ∀ (x y z : Q) (t : ℝ), B x (y + t • z) = B x y + t * B x z)
    (hCL : ∀ (x y z : Q) (t : ℝ), C (x + t • y) z = C x z + t * C y z)
    (hCR : ∀ (x y z : Q) (t : ℝ), C x (y + t • z) = C x y + t * C x z)
    (y z : Q) (hy : y.re = 0) (hz : z.re = 0) (he : normSq y = normSq z)
    (hp : 0 < normSq y) (hne : y ≠ z) (hneg : y ≠ -z)
    (hP : axes B y ∧ ¬ axes C y) (hQ : axes B z ∧ ¬ axes C z) :
    ∃ f : ℕ → Q, Function.Injective f ∧ ∀ n, (f n).re = 0 ∧ normSq (f n) = normSq y ∧
      axes B (f n) ∧ ¬ axes C (f n) := by
  obtain ⟨t, ht, ht'⟩ := slopes C hCL hCR y z hQ.2
  have normalize (w : Q) (hw : w ≠ 0) : ∃ k : ℝ, k ≠ 0 ∧ normSq (k • w) = normSq y := by
    have h : 0 < normSq w := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hw).symm
    have hr := div_pos hp h
    refine ⟨Real.sqrt (normSq y / normSq w), (Real.sqrt_pos.mpr hr).ne', ?_⟩
    rw [normSq_smul, Real.sq_sqrt hr.le, div_mul_cancel₀ _ h.ne']
  have hw (n : ℕ) : y + t n • z ≠ 0 := by
    intro h
    have he' : (1 : ℝ) • y = (-t n) • z := by
      rw [eq_neg_of_add_eq_zero_left h]
      ext <;> simp [smul_eq_mul]
    exact one_ne_zero (independent y z he hp hne hneg _ _ he').1
  choose k hk hn using fun n => normalize _ (hw n)
  refine ⟨fun n => k n • (y + t n • z), ?_, ?_⟩
  · intro m n h
    have hd (a b : ℝ) : a • (y + b • z) = a • y + (a*b) • z := by
      ext <;> simp [smul_eq_mul] <;> ring
    dsimp only at h
    rw [hd, hd] at h
    have hs : (k m - k n) • y = (k n * t n - k m * t m) • z := by
      have sub (a b : ℝ) (w : Q) : (a-b) • w = a • w - b • w := by
        ext <;> simp [smul_eq_mul, sub_mul]
      rw [sub, sub]
      apply sub_eq_sub_iff_add_eq_add.mpr
      exact h.trans (add_comm _ _)
    obtain ⟨h₁,h₂⟩ := independent y z he hp hne hneg _ _ hs
    rw [sub_eq_zero.mp h₁] at h₂
    exact ht (mul_left_cancel₀ (hk n) (sub_eq_zero.mp h₂).symm)
  · intro n
    refine ⟨by simp [hy, hz], hn n, ?_, ?_⟩
    · exact (axes_scale _ hBL hBR _ _ (hk n)).mpr
        (axes_line _ hBL hBR _ _ _ hP.1 hQ.1)
    · exact fun h => ht' n ((axes_scale _ hCL hCR _ _ (hk n)).mp h)

end HiddenSpectrum
