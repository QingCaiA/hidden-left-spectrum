import HiddenSpectrum
import Lean

open Lean
open HiddenSpectrum

/- The original predicates and the coordinate tests. -/
#print HiddenSpectrum.octMul
#print HiddenSpectrum.leftO
#print HiddenSpectrum.leftH
#print HiddenSpectrum.hidden
#print HiddenSpectrum.nonreal
#print HiddenSpectrum.hermitian
#print HiddenSpectrum.disc
#print HiddenSpectrum.gramDisc
#print HiddenSpectrum.moore
#print HiddenSpectrum.directions
#print HiddenSpectrum.axes
#print HiddenSpectrum.form

/- Statements and transitive axiom sets of all named public theorems. -/
#check HiddenSpectrum.kernel_adjoint
#print axioms HiddenSpectrum.kernel_adjoint
#check HiddenSpectrum.axes_iff
#print axioms HiddenSpectrum.axes_iff
#check HiddenSpectrum.axes_neg
#print axioms HiddenSpectrum.axes_neg
#check HiddenSpectrum.conj_hermitian
#print axioms HiddenSpectrum.conj_hermitian
#check HiddenSpectrum.star_nonreal
#print axioms HiddenSpectrum.star_nonreal
#check HiddenSpectrum.pivot
#print axioms HiddenSpectrum.pivot
#check HiddenSpectrum.disc_nonneg
#print axioms HiddenSpectrum.disc_nonneg
#check HiddenSpectrum.left_disc
#print axioms HiddenSpectrum.left_disc
#check HiddenSpectrum.disc_star
#print axioms HiddenSpectrum.disc_star
#check HiddenSpectrum.hidden_disc
#print axioms HiddenSpectrum.hidden_disc
#check HiddenSpectrum.full_disc
#print axioms HiddenSpectrum.full_disc
#check HiddenSpectrum.form_left
#print axioms HiddenSpectrum.form_left
#check HiddenSpectrum.form_right
#print axioms HiddenSpectrum.form_right
#check HiddenSpectrum.form_scale
#print axioms HiddenSpectrum.form_scale
#check HiddenSpectrum.form_even
#print axioms HiddenSpectrum.form_even
#check HiddenSpectrum.family_hidden
#print axioms HiddenSpectrum.family_hidden
#check HiddenSpectrum.family_infinitely_many
#print axioms HiddenSpectrum.family_infinitely_many
#check HiddenSpectrum.family_exists
#print axioms HiddenSpectrum.family_exists
#check HiddenSpectrum.planar_example
#print axioms HiddenSpectrum.planar_example
#check HiddenSpectrum.family_hermitian
#print axioms HiddenSpectrum.family_hermitian
#check HiddenSpectrum.family_conj
#print axioms HiddenSpectrum.family_conj
#check HiddenSpectrum.family_ordinary_disc_iff
#print axioms HiddenSpectrum.family_ordinary_disc_iff
#check HiddenSpectrum.family_disc_iff
#print axioms HiddenSpectrum.family_disc_iff
#check HiddenSpectrum.family_infinite
#print axioms HiddenSpectrum.family_infinite
#check HiddenSpectrum.form_im
#print axioms HiddenSpectrum.form_im
#check HiddenSpectrum.form_nonneg
#print axioms HiddenSpectrum.form_nonneg
#check HiddenSpectrum.directions_iff
#print axioms HiddenSpectrum.directions_iff
#check HiddenSpectrum.hidden_sphere
#print axioms HiddenSpectrum.hidden_sphere
#check HiddenSpectrum.nonreal_iff
#print axioms HiddenSpectrum.nonreal_iff
#check HiddenSpectrum.hidden_iff
#print axioms HiddenSpectrum.hidden_iff
#check HiddenSpectrum.hidden_conjugate
#print axioms HiddenSpectrum.hidden_conjugate
#check HiddenSpectrum.gram_positive
#print axioms HiddenSpectrum.gram_positive
#check HiddenSpectrum.gram_kernel
#print axioms HiddenSpectrum.gram_kernel
#check HiddenSpectrum.moore_zero
#print axioms HiddenSpectrum.moore_zero
#check HiddenSpectrum.moore_nonneg
#print axioms HiddenSpectrum.moore_nonneg
#check HiddenSpectrum.hidden_split
#print axioms HiddenSpectrum.hidden_split
#check HiddenSpectrum.leftH_iff
#print axioms HiddenSpectrum.leftH_iff
#check HiddenSpectrum.orbit_infinite
#print axioms HiddenSpectrum.orbit_infinite
#check HiddenSpectrum.planar_hermitian
#print axioms HiddenSpectrum.planar_hermitian
#check HiddenSpectrum.planar_tau
#print axioms HiddenSpectrum.planar_tau
#check HiddenSpectrum.planar_nonreal
#print axioms HiddenSpectrum.planar_nonreal
#check HiddenSpectrum.planar_no_real
#print axioms HiddenSpectrum.planar_no_real
#check HiddenSpectrum.planar_disc
#print axioms HiddenSpectrum.planar_disc
#check HiddenSpectrum.polar_zero
#print axioms HiddenSpectrum.polar_zero
#check HiddenSpectrum.disc_tilted
#print axioms HiddenSpectrum.disc_tilted
#check HiddenSpectrum.on_sphere_nonreal
#print axioms HiddenSpectrum.on_sphere_nonreal
#check HiddenSpectrum.sphere_eval
#print axioms HiddenSpectrum.sphere_eval
#check HiddenSpectrum.sphere_test
#print axioms HiddenSpectrum.sphere_test
#check HiddenSpectrum.two_directions
#print axioms HiddenSpectrum.two_directions
#check HiddenSpectrum.sphere_cases
#print axioms HiddenSpectrum.sphere_cases

/- Also audit the union over every local declaration, including private lemmas. -/
run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`HiddenSpectrum).isPrefixOf name then
      for n in data.constNames do names := names.insert n
  if names.size == 0 then throwError "No local declarations"
  let visit : CollectAxioms.M Unit := names.toArray.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"PASS transitive axiom audit for {names.size} declarations, union {state.axioms}"
