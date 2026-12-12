import HiddenSpectrum.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Left eigenvalues over ℍ and its Cayley–Dickson double, with the same
embedded quaternionic scalar in both problems. -/
noncomputable section
namespace HiddenSpectrum

abbrev O := Q × Q

/-- (x + yℓ)(u + vℓ) with doubling parameter −1. -/
noncomputable def octMul (a b : O) : O :=
  (a.1*b.1 - star b.2*a.2, b.2*a.1 + a.2*star b.1)

noncomputable def embed (x : Q) : O := (x, 0)

def leftH (M : M3) (l : Q) : Prop :=
  ∃ v : Fin 3 → Q, v ≠ 0 ∧ ∀ i,
    M i 0*v 0 + M i 1*v 1 + M i 2*v 2 = l*v i

def leftO (M : M3) (l : Q) : Prop :=
  ∃ v : Fin 3 → O, v ≠ 0 ∧ ∀ i,
    octMul (embed (M i 0)) (v 0) + octMul (embed (M i 1)) (v 1) +
      octMul (embed (M i 2)) (v 2) = octMul (embed l) (v i)

def hidden (M : M3) (l : Q) : Prop := leftO M l ∧ ¬ leftH M l

theorem hidden_split (M : M3) (l : Q) :
    hidden M l ↔ leftH (conjM M) (star l) ∧ ¬ leftH M l := by
  constructor
  · rintro ⟨⟨v, hv, h⟩, hn⟩
    have hz : (fun i => (v i).1) = 0 := by
      by_contra ne
      apply hn
      refine ⟨_, ne, fun i => ?_⟩
      simpa [octMul, embed] using congrArg Prod.fst (h i)
    refine ⟨⟨fun i => star (v i).2, ?_, fun i => ?_⟩, hn⟩
    · intro he
      apply hv
      funext i
      exact Prod.ext (congrFun hz i) (by
        have hi : star (v i).2 = 0 := congrFun he i
        simpa using congrArg star hi)
    · simpa [octMul, embed, conjM, star_mul] using congrArg star (congrArg Prod.snd (h i))
  · rintro ⟨⟨v, hv, h⟩, hn⟩
    refine ⟨⟨fun i => (0, star (v i)), ?_, fun i => ?_⟩, hn⟩
    · intro he
      apply hv
      funext i
      have hi : star (v i) = 0 := congrArg Prod.snd (congrFun he i)
      simpa using congrArg star hi
    · apply Prod.ext
      · simp [octMul, embed]
      · simpa [octMul, embed, conjM, star_mul] using congrArg star (h i)

def shiftedKernel (M : M3) (l : Q) : Prop :=
  kernel (M 0 0 - l) (M 0 1) (M 0 2) (M 1 0) (M 1 1 - l) (M 1 2)
    (M 2 0) (M 2 1) (M 2 2 - l)

theorem leftH_iff (M : M3) (l : Q) : leftH M l ↔ shiftedKernel M l := by
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_, ?_, ?_⟩
    · by_contra! he
      apply hv
      funext i
      fin_cases i
      · exact he.1
      · exact he.2.1
      · exact he.2.2
    · rw [sub_mul, ← h 0]
      abel
    · rw [sub_mul, ← h 1]
      abel
    · rw [sub_mul, ← h 2]
      abel
  · rintro ⟨x, y, z, hn, h₀, h₁, h₂⟩
    refine ⟨![x,y,z], ?_, ?_⟩
    · intro he
      rcases hn with hx | hy | hz
      · exact hx (congrFun he 0)
      · exact hy (congrFun he 1)
      · exact hz (congrFun he 2)
    · intro i
      fin_cases i
      · change M 0 0*x + M 0 1*y + M 0 2*z = l*x
        apply sub_eq_zero.mp
        rw [sub_mul] at h₀
        convert h₀ using 1
        abel
      · change M 1 0*x + M 1 1*y + M 1 2*z = l*y
        apply sub_eq_zero.mp
        rw [sub_mul] at h₁
        convert h₁ using 1
        abel
      · change M 2 0*x + M 2 1*y + M 2 2*z = l*z
        apply sub_eq_zero.mp
        rw [sub_mul] at h₂
        convert h₂ using 1
        abel

end HiddenSpectrum
