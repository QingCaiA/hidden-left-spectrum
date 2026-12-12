import HiddenSpectrum.Geometry
import HiddenSpectrum.Orbit

/-! Angular cardinalities. The real coordinate is fixed, so distinct
imaginary parts label distinct eigenvalues. -/
noncomputable section
namespace HiddenSpectrum
open Quaternion

def onSlice (M : M3) (x s : ℝ) (y : Q) : Prop :=
  y.re = 0 ∧ normSq y = s ∧ hidden M ((x : Q) + y)

theorem two_directions {M : M3} (h : hermitian M) (x s : ℝ) (hs : 0 < s)
    (y z : Q) (hy : onSlice M x s y) (hz : onSlice M x s z) (hne : y ≠ z) (hneg : y ≠ -z) :
    ∃ f : ℕ → Q, Function.Injective f ∧ ∀ n, onSlice M x s (f n) := by
  let S := slice (conjM M) x s
  let T := slice M x s
  obtain ⟨f,hf,he⟩ := orbit_infinite (form S) (form T)
    (form_left S) (form_right S) (form_left T) (form_right T)
    y z hy.1 hz.1 (hy.2.1.trans hz.2.1.symm) (hy.2.1.symm ▸ hs) hne hneg
    ((hidden_sphere h x s y hy.1 hy.2.1 hs).mp hy.2.2)
    ((hidden_sphere h x s z hz.1 hz.2.1 hs).mp hz.2.2)
  refine ⟨f, hf, fun n => ?_⟩
  obtain ⟨hp,hr,hdir⟩ := he n
  have hr' := hr.trans hy.2.1
  exact ⟨hp,hr',(hidden_sphere h x s _ hp hr' hs).mpr hdir⟩

/-- At fixed real part and strictly positive squared imaginary radius,
the surviving directions are empty, an antipodal pair, or infinite. -/
theorem sphere_cases {M : M3} (h : hermitian M) (x s : ℝ) (hs : 0 < s) :
    (∀ y : Q, ¬ onSlice M x s y) ∨
    (∃ y : Q, y ≠ -y ∧ ∀ z : Q, onSlice M x s z ↔ z = y ∨ z = -y) ∨
    (∃ f : ℕ → Q, Function.Injective f ∧ ∀ n, onSlice M x s (f n)) := by
  by_cases h₁ : ∃ y, onSlice M x s y
  · obtain ⟨y,hy⟩ := h₁
    by_cases h₂ : ∃ z, onSlice M x s z ∧ z ≠ y ∧ z ≠ -y
    · obtain ⟨z,hz,hn,hneg⟩ := h₂
      exact Or.inr (Or.inr (two_directions h x s hs z y hz hy hn hneg))
    · have hp : 0 < normSq y := hy.2.1.symm ▸ hs
      have hne : y ≠ -y := by
        intro he
        have part (g : Q → ℝ) (hg : g (-y) = -g y) : g y = 0 := by
          have h₀ := congrArg g he
          linarith
        have hz : y = 0 := Quaternion.ext y 0 hy.1 (part (fun v => v.imI) rfl)
          (part (fun v => v.imJ) rfl) (part (fun v => v.imK) rfl)
        exact (normSq_ne_zero.mp hp.ne') hz
      refine Or.inr (Or.inl ⟨y,hne,fun z => ?_⟩)
      constructor
      · intro hz
        by_cases heq : z = y
        · exact Or.inl heq
        · exact Or.inr (Classical.byContradiction fun hneg => h₂ ⟨z,hz,heq,hneg⟩)
      · rintro (rfl | rfl)
        · exact hy
        · have hv := (hidden_conjugate h (on_sphere_nonreal x y hy.1 hp)).mpr hy.2.2
          rw [star_add, star_coe, Quaternion.star_eq_neg.mpr hy.1] at hv
          exact ⟨by simp [hy.1], (normSq_neg y).trans hy.2.1, hv⟩
  · exact Or.inl fun y he => h₁ ⟨y,he⟩

end HiddenSpectrum
