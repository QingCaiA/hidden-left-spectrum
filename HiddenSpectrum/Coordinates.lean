import HiddenSpectrum.Basic

/-! Three real coordinate equations for the polarized form on imaginary quaternions. -/
noncomputable section
namespace HiddenSpectrum
open Quaternion

def axes (B : Q → Q → ℝ) (y : Q) : Prop :=
  B y ⟨0, 1, 0, 0⟩ + B ⟨0, 1, 0, 0⟩ y = 0 ∧
  B y ⟨0, 0, 1, 0⟩ + B ⟨0, 0, 1, 0⟩ y = 0 ∧
  B y ⟨0, 0, 0, 1⟩ + B ⟨0, 0, 0, 1⟩ y = 0

theorem axes_iff (B : Q → Q → ℝ)
    (hL : ∀ (x y z : Q) (t : ℝ), B (x + t • y) z = B x z + t * B y z)
    (hR : ∀ (x y z : Q) (t : ℝ), B x (y + t • z) = B x y + t * B x z)
    (hi : ∀ x y : Q, B x y = B x.im y.im) (y : Q) :
    (∀ z : Q, B y z + B z y = 0) ↔ axes B y := by
  constructor
  · exact fun h => ⟨h _, h _, h _⟩
  · rintro ⟨hI, hJ, hK⟩ z
    have hz : B y z = B y z.im := (hi y z).trans (hi y z.im).symm
    have hz' : B z y = B z.im y := (hi z y).trans (hi z.im y).symm
    let i : Q := ⟨0, 1, 0, 0⟩
    let j : Q := ⟨0, 0, 1, 0⟩
    let k : Q := ⟨0, 0, 0, 1⟩
    have decomp : z.im = (0 : Q) + z.imI • i + z.imJ • j + z.imK • k := by
      ext <;> simp [smul_eq_mul, i, j, k]
    have step (u v : Q) (t : ℝ) (hu : B y u + B u y = 0) (hv : B y v + B v y = 0) :
        B y (u + t • v) + B (u + t • v) y = 0 := by
      rw [hL, hR]
      linarith [congrArg (fun x : ℝ => t * x) hv]
    have h₁ : B 0 y = 0 := by simpa using (hL 0 0 y 1).symm
    have h₂ : B y 0 = 0 := by simpa using (hR y 0 0 1).symm
    rw [hz, hz', decomp]
    have h₀ : B y 0 + B 0 y = 0 := by rw [h₁, h₂, zero_add]
    exact step _ k z.imK (step _ j z.imJ (step 0 i z.imI h₀ hI) hJ) hK

theorem axes_neg (B : Q → Q → ℝ)
    (hL : ∀ (x y z : Q) (t : ℝ), B (x + t • y) z = B x z + t * B y z)
    (hR : ∀ (x y z : Q) (t : ℝ), B x (y + t • z) = B x y + t * B x z)
    (y : Q) : axes B (-y) ↔ axes B y := by
  have h (z : Q) : B (-y) z + B z (-y) = 0 ↔ B y z + B z y = 0 := by
    have h₁ : B 0 z = 0 := by simpa using (hL 0 0 z 1).symm
    have h₂ : B z 0 = 0 := by simpa using (hR z 0 0 1).symm
    have he : (-1 : ℝ) • y = -y := by ext <;> simp [smul_eq_mul]
    have hl : B (-y) z = -B y z := by simpa [h₁, he] using hL 0 y z (-1)
    have hr : B z (-y) = -B z y := by simpa [h₂, he] using hR z 0 y (-1)
    rw [hl, hr, ← neg_add, neg_eq_zero]
  simp only [axes, h]

end HiddenSpectrum
