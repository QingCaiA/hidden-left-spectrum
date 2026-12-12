# Hidden left eigenvalues on quaternionic spheres

Research note, 12 December 2026

## Problem and conventions

Shezifi and Vishkautsan ask for an explicit description of the nonreal hidden left eigenvalues of a Hermitian quaternionic matrix of order three in [Question 6.13(2), version 1](https://arxiv.org/html/2612.13949v1#S6.SS4). We give an entrywise test and a description by linear equations on each sphere of candidates. All matrices below have order three, with entries in the real Hamilton quaternions. The scalar stays in $\mathbb H$ even when the vector space is enlarged.

Write $\overline M$ for **entrywise** conjugation and $M^*$ for the conjugate transpose. Take $M=M^*$. In [the original Definition 1.1](https://arxiv.org/html/2612.13949v1#S1), a hidden left eigenvalue $\lambda$ means that $Mv=\lambda v$ has a nonzero solution in $\mathbb O^3$ and has no nonzero solution in $\mathbb H^3$. The scalar acts on the left in every row. The formalization uses pairs in $\mathbb H\oplus\mathbb H\ell$ with the source's doubling parameter $-1$.

$$
(q,r)(u,v)=(qu-\bar v r,\ vq+r\bar u).
$$

The formal entry point is [Octonions.lean](HiddenSpectrum/Octonions.lean). Matrix indices in Lean start at zero.

## 1. An entrywise real test

Define $N=M-\lambda I$ and $D_M(\lambda)=m(N^*N)$, where

$$
m\begin{pmatrix}p&B&C\\ \bar B&q&A\\ \bar C&\bar A&r\end{pmatrix}
=pqr-p|A|^2-q|C|^2-r|B|^2+2\operatorname{Re}(BA\bar C).
$$

Here $p,q,r$ are real. This is the Moore determinant convention of the source's Section 6.4. The implementation uses the three column norms squared and the ordered column products $\sum_i\bar N_{ij}N_{ik}$. For **every** nonreal $\lambda$, the criterion is

$$
\boxed{\quad \lambda\text{ is hidden left for }M
\iff D_{\bar M}(\bar\lambda)=0\ \land\ D_M(\lambda)\ne 0.\quad}
$$

See [`hidden_disc` and `full_disc`](HiddenSpectrum/Criterion.lean). Evaluation uses only arithmetic, conjugation and real components. There is no division by a candidate-dependent expression.

**Proof.** Split the octonionic vector into two quaternionic vectors. The first solves the original equation. Conjugating the second component gives the left equation for $(\bar M,\bar\lambda)$. In the hidden case the first component must be zero. Conversely a solution of the conjugate equation supplies an octonionic vector with first component zero. This is the order-three formalization of the source's Corollary 3.6(1).

The right kernels of $N$ and $N^*N$ agree by the sum of three squared norms. Since $M_{11}$ is real and $\lambda$ is nonreal, the first diagonal entry $p$ of the Gram matrix is positive. Eliminating the first coordinate gives a scaled Hermitian two-by-two problem with diagonal $pq-|B|^2,pr-|C|^2$ and upper entry $pA-\bar B C$. Its determinant is $p\,m(N^*N)$. The proof handles zero entries in the reduced system, proves nonnegativity for the Gram matrix, and identifies singularity with vanishing of $m$. See [Gram.lean](HiddenSpectrum/Gram.lean) and [Moore.lean](HiddenSpectrum/Moore.lean).

## 2. Explicit directions on a sphere

Fix $x\in\mathbb R$ and $s>0$. Write $\lambda=x+y$ with $\operatorname{Re}y=0$ and $|y|^2=s$. Compute

$$
H=M-xI,\qquad G=H^*H+sI.
$$

Use $p,q,r,B,C,A$ for the entries of $G$ as above. Let $b=M_{12},c=M_{13},a=M_{23}$. For imaginary $u$ put $F_e(u)=ue-eu$ and use $\langle u,v\rangle=\operatorname{Re}(\bar u v)$ on quaternions. Form the real bilinear expression

$$
\begin{aligned}
L_M(u,v)={}&m(G)\langle u,v\rangle\\
&-s\left(p\langle F_a(u),F_a(v)\rangle+q\langle F_c(u),F_c(v)\rangle+r\langle F_b(u),F_b(v)\rangle\right)\\
&+2s\operatorname{Re}\left(
F_b(u)F_a(v)\bar C+F_b(u)A\overline{F_c(v)}
+B F_a(u)\overline{F_c(v)}\right).
\end{aligned}
$$

The dependence on $x,s$ is implicit. Define $K_M(x,s)$ by three homogeneous real equations on imaginary $y$,

$$
L_M(y,e)+L_M(e,y)=0\qquad(e=i,j,k).
$$

For the conjugate matrix, recompute all the coefficients with $\bar M$. The entire answer on this sphere is

$$
\boxed{\quad \{x+y:\ \operatorname{Re}y=0,\ |y|^2=s,\ y\in K_{\bar M}(x,s)\setminus K_M(x,s)\}.\quad}
$$

In particular, keep the directions satisfying all three equations for $\bar M$ and discard those satisfying all three for $M$. This describes the set without computing either left spectrum in advance. The real part and squared radius remain free parameters. See [`hidden_sphere` and `hidden_iff`](HiddenSpectrum/Geometry.lean).

**Proof.** The shifted Gram matrix has the same diagonal as $G$, and its three upper entries acquire the corrections $F_b(y),F_c(y),F_a(y)$. Expand the Moore formula at $y$ and $-y$ together. The resulting identity is

$$
2L_M(y,y)=s\left(D_M(x+y)+D_M(x-y)\right).
$$

Both determinants are nonnegative. The shifts are adjoints, so the two determinants vanish together. The proof of this last equivalence uses [adjoint elimination](HiddenSpectrum/Adjoint.lean), without assuming equality of their values. Thus $L_M(y,y)=0$ detects exactly the ordinary left eigenvalues on the sphere. Bilinearity and rescaling give nonnegativity of the quadratic form on the whole imaginary space.

If $L_M(y,y)=0$, nonnegativity at $y+tz$ forces $L_M(y,z)+L_M(z,y)=0$ for every $z$. The converse follows by setting $z=y$. Testing the three coordinate vectors suffices. Conjugating the scalar changes the direction to its negative, which preserves the homogeneous equations. Apply Section 1. See [Direction.lean](HiddenSpectrum/Direction.lean), [Shift.lean](HiddenSpectrum/Shift.lean), [Polar.lean](HiddenSpectrum/Polar.lean) and [Coordinates.lean](HiddenSpectrum/Coordinates.lean).

**How many directions can survive?** At fixed $x$ and $s>0$ the answer is empty, one antipodal pair, or an infinite set. Indeed, given two distinct surviving directions $y,z$ with $y\ne-z$, take $y+tz$ and rescale to squared norm $s$. The required equations hold along this entire line. Two different excluded slopes would put $z$ in the excluded kernel by subtraction. The proof selects infinitely many admissible slopes and proves injectivity after rescaling. See [Orbit.lean](HiddenSpectrum/Orbit.lean) and [`sphere_cases`](HiddenSpectrum/SphereCases.lean).

## 3. A family with an exact existence condition

For arbitrary real $a,b,c,d$, take

$$
M(a,b,c,d)=\begin{pmatrix}d&-bk&aj\\bk&d&-ai\\-aj&ai&c\end{pmatrix}.
$$

The nonreal hidden left spectrum is nonempty exactly when $a\ne0$, $b\ne0$ and $c=d-b$. In that case it is the circle in the $1,k$ plane with its real points removed,

$$
\{x+rk:\ (x-c)^2+r^2=2a^2,\ r\ne0\}.
$$

The proof in [Family.lean](HiddenSpectrum/Family.lean) separates the horizontal and axial terms of the Gram determinant and handles the zero parameters. [Examples.lean](HiddenSpectrum/Examples.lean) gives `family_hidden`, `family_exists` and `family_infinitely_many`. The last constructs an injection from $\mathbb N$ for every $a,b\ne0$ and every $d$ with $c=d-b$.

## 4. A zero triple product

With $\tau$ defined as in Proposition 6.11 of the source, consider

$$
P=\begin{pmatrix}0&k&-i-j\\-k&0&1-k\\i+j&1+k&0\end{pmatrix}.
$$

Here $\tau(P)=0$. There is no real hidden left eigenvalue, yet $-i$ is a hidden left eigenvalue. In fact $D_{\bar P}(i)=0$ and $D_P(-i)=16$. The real exclusion is proved directly using the intertwiner $i-j$. This distinguishes the nonreal problem from the real one without contradicting Proposition 6.11. See [Planar.lean](HiddenSpectrum/Planar.lean) and [`planar_example`](HiddenSpectrum/Examples.lean).

## Context

The conjugate-matrix reduction and the Moore formula are prior work in [Shezifi and Vishkautsan](https://arxiv.org/abs/2612.13949v1). For earlier work on ordinary quaternionic left spectra and characteristic functions see Macías-Virgós and Pereira-Sáez, [arXiv:1005.0474](https://arxiv.org/abs/1005.0474) and [arXiv:1210.3009](https://arxiv.org/abs/1210.3009). The focus here is the directional description for hidden values, the parameter family and the zero-triple-product example. This note addresses Question 6.13(2) only. It makes no claim of peer review or priority.
