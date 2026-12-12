import HiddenSpectrum.Criterion
import HiddenSpectrum.Family
import HiddenSpectrum.Planar

/-! Exact results stated with the original eigenvector quantifiers. -/
noncomputable section
namespace HiddenSpectrum

/-- The entire nonreal hidden left spectrum of the four-parameter family. -/
theorem family_hidden (a b c d : ℝ) (l : Q) :
    nonreal l ∧ hidden (family a b c d) l ↔
      b ≠ 0 ∧ c = d-b ∧ l.imI = 0 ∧ l.imJ = 0 ∧ l.imK ≠ 0 ∧
        (c-l.re)^2 + l.imK^2 = 2*a^2 :=
  (full_disc (family_hermitian a b c d) l).trans (family_disc_iff a b c d l)

theorem family_infinitely_many (a b d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : ℕ → Q, Function.Injective f ∧
      ∀ n, nonreal (f n) ∧ hidden (family a b (d-b) d) (f n) := by
  obtain ⟨f, hf, he⟩ := family_infinite a b d ha hb
  exact ⟨f, hf, fun n => (full_disc (family_hermitian _ _ _ _) _).mpr (he n)⟩

theorem family_exists (a b c d : ℝ) :
    (∃ l : Q, nonreal l ∧ hidden (family a b c d) l) ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c = d-b := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hb,hc,_,_,hk,he⟩ := (family_hidden a b c d l).mp hl
    refine ⟨?_,hb,hc⟩
    intro ha
    rw [ha] at he
    nlinarith [sq_nonneg (c-l.re), sq_pos_of_ne_zero hk]
  · rintro ⟨ha,hb,rfl⟩
    obtain ⟨f,_,he⟩ := family_infinitely_many a b d ha hb
    exact ⟨f 0, he 0⟩

/-- Vanishing triple product and no real hidden left eigenvalue,
yet a nonreal hidden left eigenvalue. -/
theorem planar_example :
    hermitian planar ∧ tau planar = 0 ∧ (∀ t : ℝ, ¬ hidden planar (t : Q)) ∧
    nonreal planarValue ∧ hidden planar planarValue := by
  refine ⟨planar_hermitian, planar_tau, planar_no_real, planar_nonreal, ?_⟩
  apply (hidden_disc planar_hermitian planar_nonreal).mpr
  exact ⟨planar_disc.1, by rw [planar_disc.2]; norm_num⟩

end HiddenSpectrum
