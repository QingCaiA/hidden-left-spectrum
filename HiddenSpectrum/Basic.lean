import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Coordinates, right kernels and the real Moore determinant in dimension three. -/
noncomputable section
namespace HiddenSpectrum

abbrev Q := Quaternion ℝ
abbrev M3 := Fin 3 → Fin 3 → Q

def hermitian (M : M3) : Prop := ∀ i j, star (M j i) = M i j

def nonreal (l : Q) : Prop := l ≠ (l.re : Q)

noncomputable def conjM (M : M3) : M3 := fun i j => star (M i j)

def kernel (p b c d q a e f r : Q) : Prop :=
  ∃ x y z : Q, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    p*x + b*y + c*z = 0 ∧ d*x + q*y + a*z = 0 ∧ e*x + f*y + r*z = 0

def positive (p q r : ℝ) (b c a : Q) : Prop :=
  ∀ x y z : Q,
    0 ≤ (star x * ((p : Q)*x + b*y + c*z) +
         star y * (star b*x + (q : Q)*y + a*z) +
         star z * (star c*x + star a*y + (r : Q)*z)).re

open Quaternion

noncomputable def moore (p q r : ℝ) (b c a : Q) : ℝ :=
  p*q*r - p*normSq a - q*normSq c - r*normSq b + 2*(b*a*star c).re

noncomputable def colNorm (x y z : Q) : ℝ := normSq x + normSq y + normSq z

noncomputable def pair (x y z X Y Z : Q) : Q := star x*X + star y*Y + star z*Z

noncomputable def gramDisc (p b c d q a e f r : Q) : ℝ :=
  moore (colNorm p d e) (colNorm b q f) (colNorm c a r)
    (pair p d e b q f) (pair p d e c a r) (pair b q f c a r)

noncomputable def disc (M : M3) (l : Q) : ℝ :=
  gramDisc (M 0 0 - l) (M 0 1) (M 0 2) (M 1 0) (M 1 1 - l) (M 1 2)
    (M 2 0) (M 2 1) (M 2 2 - l)

end HiddenSpectrum
