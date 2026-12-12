import HiddenSpectrum.Octonions

/-!
# A Hermitian example with zero scalar triple product

In this example quaternionic conjugation of every entry can be realized by
the same inner automorphism. This rules out all real hidden left eigenvalues.
-/
noncomputable section
namespace HiddenSpectrum
open Quaternion

/-- The scalar triple product of the imaginary parts in positions
(2,1), (3,1), (3,2), in the order of Proposition 6.11 of the source paper. -/
noncomputable def tau (M : M3) : ℝ :=
  let a := M 1 0
  let b := M 2 0
  let c := M 2 1
  a.imI * (b.imJ*c.imK - b.imK*c.imJ) +
  a.imJ * (b.imK*c.imI - b.imI*c.imK) +
  a.imK * (b.imI*c.imJ - b.imJ*c.imI)

/-- Rows are (0, k, −i−j), (−k, 0, 1−k), (i+j, 1+k, 0). -/
noncomputable def planar : M3 := fun i j =>
  if i = 0 then
    if j = 0 then 0 else if j = 1 then ⟨0,0,0,1⟩ else ⟨0,-1,-1,0⟩
  else if i = 1 then
    if j = 0 then ⟨0,0,0,-1⟩ else if j = 1 then 0 else ⟨1,0,0,-1⟩
  else
    if j = 0 then ⟨0,1,1,0⟩ else if j = 1 then ⟨1,0,0,1⟩ else 0

noncomputable def planarValue : Q := ⟨0,-1,0,0⟩

theorem planar_hermitian : hermitian planar := by
  intro i j
  fin_cases i <;> fin_cases j <;> ext <;> norm_num [planar, Fin.ext_iff]

theorem planar_tau : tau planar = 0 := by
  norm_num [tau, planar, Fin.ext_iff]

theorem planar_nonreal : nonreal planarValue := by
  intro h
  have e := congrArg (fun x : Q => x.imI) h
  norm_num [planarValue] at e

private noncomputable def normalVec : Q := ⟨0,1,-1,0⟩

private theorem normalVec_ne : normalVec ≠ 0 := by
  intro h
  have e := congrArg (fun x : Q => x.imI) h
  norm_num [normalVec] at e

private theorem intertwine (i j : Fin 3) :
    planar i j * normalVec = normalVec * conjM planar i j := by
  fin_cases i <;> fin_cases j <;> ext <;>
    norm_num [planar, conjM, normalVec, Fin.ext_iff, mul_re, mul_imI, mul_imJ, mul_imK]

theorem planar_no_real (t : ℝ) : ¬ hidden planar (t : Q) := by
  intro h
  obtain ⟨⟨v, hv, e⟩, hn⟩ := (hidden_split _ _).mp h
  apply hn
  refine ⟨fun i => normalVec * v i, ?_, ?_⟩
  · intro he
    apply hv
    funext i
    have hi : normalVec * v i = 0 := congrFun he i
    exact (mul_eq_zero.mp hi).resolve_left normalVec_ne
  · intro i
    have hi := e i
    rw [star_coe] at hi
    rw [← mul_assoc, ← mul_assoc (planar i 1), ← mul_assoc (planar i 2),
        intertwine, intertwine, intertwine, mul_assoc, mul_assoc, mul_assoc,
        ← mul_add, ← mul_add, hi, ← mul_assoc, ← coe_commutes t normalVec, mul_assoc]

theorem planar_disc : disc (conjM planar) (star planarValue) = 0 ∧
    disc planar planarValue = 16 := by
  norm_num [disc, conjM, planar, planarValue, gramDisc, moore, colNorm, pair,
    normSq_def', Fin.ext_iff, mul_re, mul_imI, mul_imJ, mul_imK]

end HiddenSpectrum
