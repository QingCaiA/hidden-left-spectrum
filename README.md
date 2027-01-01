# Hidden left eigenvalues of 3 × 3 quaternionic Hermitian matrices

A hidden left eigenvalue here is a quaternion that admits a nonzero octonionic eigenvector but no nonzero quaternionic one. For each real part and positive imaginary radius, two real linear systems determine the full set of such nonreal values for a $3\times3$ quaternionic Hermitian matrix.

This gives an explicit description for [Shezifi and Vishkautsan, Question 6.13(2)](https://arxiv.org/html/2612.13949v1#S6.SS4). The set on each sphere is empty, an antipodal pair, or infinite.

[中文说明](README.zh-CN.md) · [Research note and formulas](NOTE.md) · [Claim map](CLAIMS.md) · [Lean check transcript](verification/check.txt)

**Literature update · 24 December 2026.** Two contemporary approaches also address Question 6.13(2). [Mingon Kim](https://aixiv.online/abs/2612.04403) bounds the number of hidden eigenvalues along an open ray. [Zixuan He's registered abstract](https://api.datacite.org/dois/10.5281/zenodo.25130644) gives a polynomial test for fixed imaginary direction. The comparison with He uses the abstract only. This work fixes real part and radius and describes the entire set of directions on the resulting sphere.

## Result

Write a candidate as $x+y$ with $x$ real and $y$ purely imaginary. For each $x$ and $s=|y|^2>0$, construct two real linear systems with three unknowns as in [Section 2 of the note](NOTE.md#2-explicit-directions-on-a-sphere). Their solution spaces are $K_M(x,s)$ and $K_{\bar M}(x,s)$, where the bar means entrywise conjugation. Keep exactly

$$
y\in K_{\bar M}(x,s)\setminus K_M(x,s),\qquad |y|^2=s.
$$

The note also gives a scalar test, a four-parameter family whose nonreal hidden values form a circle with its real points removed under an exact parameter condition, and a matrix with a nonreal hidden left eigenvalue but no real hidden left eigenvalue.

| Read the formal statement | What it establishes |
|---|---|
| [`hidden`](HiddenSpectrum/Octonions.lean) | Definition with the original nonzero eigenvectors over both algebras |
| [`full_disc`](HiddenSpectrum/Criterion.lean) | Entrywise real test, including the nonreal restriction |
| [`hidden_iff`](HiddenSpectrum/Geometry.lean) | Directional description for every Hermitian input and every quaternion |
| [`sphere_cases`](HiddenSpectrum/SphereCases.lean) | Possible cardinalities on one sphere |
| [`family_hidden`, `family_exists`, `family_infinitely_many`, `planar_example`](HiddenSpectrum/Examples.lean) | Exact parameter locus, infinitude and the example |

The description uses $x,s$ as free parameters. It does not list roots in radicals for a general input. Question 6.13(1), on higher-order real spectra, is outside the scope of this work.

## Reproduce

Use Git, Python 3.9 or later and [Elan](https://github.com/leanprover/elan) with the pinned Lean toolchain. From a fresh clone, run

```sh
git clone https://github.com/QingCaiA/hidden-left-spectrum.git
cd hidden-left-spectrum
lake exe cache get
python verify.py
```

The cache command fetches compiled Mathlib dependencies. Source builds also work. The proof checks themselves use only Lean and Lake and can be run directly.

```sh
lake env lean --version
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

[`lean-toolchain`](lean-toolchain) pins Lean 4.19.0. [`lakefile.toml`](lakefile.toml) pins Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. [`lake-manifest.json`](lake-manifest.json) fixes the transitive dependencies.

- [`Audit.lean`](Audit.lean) prints the predicates, theorem types and individual axiom lists. It checks the combined transitive dependencies of all project declarations, including private helpers, against `propext`, `Classical.choice` and `Quot.sound`.
- [`Replay.lean`](Replay.lean) collects declarations by their defining module, rejects project axioms and unsafe or partial constants, and uses `Lean.Environment.replay` with a fresh base of external dependencies. This is a second check by the Lean kernel. The external dependencies are imported, outside the project replay.
- [`verify.py`](verify.py) runs the checks and validates module and theorem coverage. `python verify.py --record` writes a new transcript only after success, with SHA-256 hashes of the proof and verification inputs.

## Research status

AI-assisted research, released as a formalized research note. The source preprint, its conjugate-matrix reduction and earlier left-spectrum work are credited in [the note](NOTE.md#context). A literature search on 12 December 2026 found the question [listed publicly](https://isitsolved.com/posed) and found no earlier answer with this directional classification. Indexing can lag. The kernel checks concern the mathematics, and cannot establish priority or peer review.
