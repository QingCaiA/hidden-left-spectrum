# Claims and formal statements

The theorem names below are in `HiddenSpectrum`. [Audit.lean](Audit.lean) asks Lean for the actual types and axiom dependencies. The [transcript](verification/check.txt) gives the results, including every other public helper theorem. The columns here distinguish the scope of a claim from intermediate hypotheses used in its proof.

## Reading the original quantifiers

| Source item | Lean representation | Check |
|---|---|---|
| [Definition 1.1 and equation (1.1)](https://arxiv.org/html/2612.13949v1#S1) | [`octMul`, `embed`, `leftH`, `leftO`, `hidden`](HiddenSpectrum/Octonions.lean) | The double uses $\gamma=-1$. Both equations use left multiplication and a nonzero vector. The scalar and entries of the octonionic equation are the embedded quaternions. |
| [Question 6.13(2)](https://arxiv.org/html/2612.13949v1#S6.SS4) | [`Q`, `M3`, `hermitian`, `nonreal`, `conjM`](HiddenSpectrum/Basic.lean) | All functions on two `Fin 3` indices with values in `Quaternion ℝ`. Hermitian means $\bar M_{ji}=M_{ij}$. The scalar differs from its embedded real part. |
| No auxiliary restrictions on the input | [`hidden_iff`](HiddenSpectrum/Geometry.lean), [`full_disc`](HiddenSpectrum/Criterion.lean) | The only hypothesis is Hermiticity. Each side incorporates the nonreal restriction. Neither statement assumes simplicity, generic entries, a nonzero off-diagonal entry or a known eigenvector. |

## Results

| Written claim | Formal theorem | Scope |
|---|---|---|
| Real entrywise criterion, Note 1 | [`hidden_disc`, `full_disc`](HiddenSpectrum/Criterion.lean) | All Hermitian inputs, with the nonreal guard as hypothesis or conjunction |
| Three linear equations for ordinary directions | [`directions_iff`](HiddenSpectrum/Geometry.lean), [`axes_iff`](HiddenSpectrum/Coordinates.lean) | Every $x\in\mathbb R$, $s>0$, $\operatorname{Re}y=0$, $|y|^2=s$ |
| Difference of the two direction kernels, Note 2 | [`hidden_sphere`, `hidden_iff`](HiddenSpectrum/Geometry.lean) | Respectively on one arbitrary sphere and for an arbitrary candidate |
| Closure under scalar conjugation | [`hidden_conjugate`](HiddenSpectrum/Geometry.lean) | Every nonreal quaternion and every Hermitian input |
| No finite direction set except the empty set and one antipodal pair | [`two_directions`, `sphere_cases`](HiddenSpectrum/SphereCases.lean), [`orbit_infinite`](HiddenSpectrum/Orbit.lean) | Every fixed $x$ and $s>0$. The infinite alternative provides an injection of $\mathbb N$ into the directions. |
| Family Hermiticity and explicit locus, Note 3 | [`family_hermitian`](HiddenSpectrum/Family.lean), [`family_hidden`](HiddenSpectrum/Examples.lean) | All four real parameters and every quaternion, including zero parameters |
| Exact existence condition | [`family_exists`](HiddenSpectrum/Examples.lean) | All real $a,b,c,d$. Existence is equivalent to $a\ne0$, $b\ne0$, $c=d-b$. |
| Infinitely many distinct hidden values | [`family_infinitely_many`](HiddenSpectrum/Examples.lean) | Every $a,b\ne0$ and every $d$, with $c=d-b$. An injection is constructed. |
| Zero triple product, absence of real hidden left values, nonreal witness, Note 4 | [`planar_example`](HiddenSpectrum/Examples.lean) | A single explicit Hermitian matrix. The exclusion is universal over real scalars. |
| Concrete determinant evaluations at the witness | [`planar_disc`](HiddenSpectrum/Planar.lean) | $D_{\bar P}(i)=0$ and $D_P(-i)=16$ for the displayed matrix |

## Proof dependencies

- [`hidden_split` and `leftH_iff`](HiddenSpectrum/Octonions.lean) handle doubling and the three shifted equations. [`pivot`](HiddenSpectrum/Criterion.lean) deduces the nonzero shift pivot from the input assumptions.
- [`gram_kernel` and `gram_positive`](HiddenSpectrum/Gram.lean) and [`moore_zero` and `moore_nonneg`](HiddenSpectrum/Moore.lean) supply the Gram test. The latter uses `det_scale`, `schur_kernel` and `schur_pos` in the same module.
- [`kernel_adjoint`](HiddenSpectrum/Adjoint.lean) yields [`disc_star`](HiddenSpectrum/Criterion.lean), an equivalence of vanishing. [`disc_tilted`, `sphere_eval` and `sphere_test`](HiddenSpectrum/Shift.lean) relate the two opposite shifts.
- [`form_left`, `form_right`, `form_scale` and `form_even`](HiddenSpectrum/Direction.lean) and [`form_nonneg`](HiddenSpectrum/Geometry.lean) justify the use of [`polar_zero`](HiddenSpectrum/Polar.lean).
- [Family.lean](HiddenSpectrum/Family.lean) contains the real factorization, the reduced test `family_ordinary_disc_iff` with its explicit $a\ne0$ hypothesis, the separate $a=0$ case, and the injection. [Planar.lean](HiddenSpectrum/Planar.lean) defines $\tau$ in the order $(M_{21},M_{31},M_{32})$ of the source and proves the real exclusion directly.
