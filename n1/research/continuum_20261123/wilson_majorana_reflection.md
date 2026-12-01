# A joint reflection-positive regulator with one adjoint Majorana field

**Codex positivity reviewer — 23 November 2026.**

This is a different regulator for the same four-dimensional pure `SU(2)`
gauge and one-adjoint-Majorana field content. It uses Wilson fermions and
the smooth admissible gauge weight proved in
`reflection_positivity_audit.md`. It has no claimed exact
Ginsparg--Wilson symmetry or finite-spacing supersymmetry. A massless
interacting critical trajectory and a continuum limit remain unproved.

## 1. Precise finite-volume statement

Take an even number $N_t=2L$ of time slices
$-L+1,\ldots,L$, with open temporal ends and any fixed finite periodic
spatial lattice. Omit hoppings and plaquettes leaving this slab. Reflect
time by $x_0\mapsto1-x_0$. Use normalized Haar measure on every link.
Write $N$ for the number of sites, so there are $12N$ Majorana
Grassmann generators.

On each plaquette use the smooth weight

$$
 W_{\beta,r}(U)=e^{\beta(\frac12\operatorname{Tr}U-1)}
 \frac{\int f_r(V)f_r(U^{-1}V)\,\mathrm dV}
      {\int f_r(V)^2\,\mathrm dV},\qquad \beta\geq0,
$$

where $f_r(\theta)=\exp[-(1-\cos r)/(\cos\theta-\cos r)]$ for
$\theta<r$, and is zero otherwise. Choose
$2\sin r<\varepsilon/2$. The previous note proves that this weight
is nonnegative, smooth, supported inside fundamental admissibility, and
has an absolutely convergent character expansion with nonnegative
coefficients.

Let $T_\mu$ be the forward covariant shift with the real orthogonal
adjoint link matrix, with the shift set to zero at an open end. Its
adjoint is the backward shift. The Wilson matrix with Wilson parameter
one and hopping parameter $\kappa$ is

$$
 D_W=1-\kappa\sum_{\mu=0}^3
       \{(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\}.
$$

The spin matrices are Hermitian Euclidean Clifford matrices. Choose the
unitary charge-conjugation matrix with
$C^T=-C$, $C\gamma_\mu C^{-1}=-\gamma_\mu^T$, and
$\det C=1$. The action is $\chi^TCD_W\chi/2$.

**Theorem.** For $0\leq\kappa\leq1/8$, the partition function is
strictly positive and finite. For every gauge-invariant positive-time
polynomial $F$, the normalized full gauge-and-Majorana functional obeys

$$
 \boxed{\langle\Theta(F)F\rangle\geq0.}
$$

The reflection $\Theta$ and the Berezin orientation are specified
below. This is the link-reflection inequality on the stated open slabs;
no assertion about a positive one-step transfer operator is needed.

## 2. Reflection and its square

On the Grassmann field the physical negative-action convention requires

$$
 \Theta\chi(x)=-C\gamma_0\chi(1-x_0,\mathbf x).
$$

The operation is antilinear and order reversing:
$\Theta(cF)=\bar c\Theta(F)$ and
$\Theta(FG)=\Theta(G)\Theta(F)$. On link functions it reflects the
oriented link and conjugates the function's coefficients. An oriented
link reversed by the reflection is replaced by its inverse.

The matrix $-C\gamma_0$ is symmetric and unitary. Therefore

$$
 (-C\gamma_0)^T=-C\gamma_0,\qquad
 \overline{(-C\gamma_0)}(-C\gamma_0)=1,
 \qquad \Theta^2\chi=\chi.
$$

The Majorana transpose identity $(CD_W)^T=-CD_W$ follows from the
real adjoint links and the displayed charge-conjugation identity.
The Wilson terms entirely in opposite halves are reflections of one
another. For example, reflecting an oriented bilinear with spin matrix
$C(1-\gamma_\mu)$ gives the reversed-endpoint spin matrix

$$
 (-C\gamma_0)^T[C(1-\gamma_\mu)]^\dagger(-C\gamma_0)
 =C(1-\gamma_0\gamma_\mu\gamma_0).
$$

For a spatial direction this is $C(1+\gamma_\mu)$; for time it is
$C(1-\gamma_0)$. These are exactly the required reflected hopping
terms. The mass term is also invariant.

## 3. A direct one-Majorana crossing calculation

For gauge-invariant observables one can set every temporal link to the
identity on an open time chain. Choose the site gauge matrices
recursively along each chain, change all spatial links and gluinos by
the same gauge transformation, and integrate out the temporal links.
Their normalized Haar integrals are one. The adjoint change of each
Grassmann field has determinant one. Thus there is no field-dependent
Jacobian, and every gauge-invariant insertion keeps its value and its
positive-time support. Open time is essential: there is no temporal
holonomy left over.

In this gauge, consider the crossing from time zero to time one at any
fixed spatial site. The two directed Majorana hopping terms combine
exactly, using Grassmann antisymmetry, to

$$
 -S_{\mathrm{cross}}=
 \kappa\chi(0)^TC(1-\gamma_0)\chi(1).
$$

Set $F=\sqrt{\kappa/2}(1-\gamma_0)\chi(1)$ just for this crossing
calculation. The entries of this column are positive-time linear
Grassmann polynomials. Since
$(1-\gamma_0)^2=2(1-\gamma_0)$,

$$
 \sum_a\Theta(F_a)F_a
 =\chi(0)^T(-C\gamma_0)^T
      \frac\kappa2(1-\gamma_0)^2\chi(1)
 =\kappa\chi(0)^TC(1-\gamma_0)\chi(1).
$$

The sum contracts all spin and adjoint color entries. It involves one
Majorana field throughout; no inference from a squared Dirac determinant
or from its square root occurs.

## 4. Berezin orientation and the positive cone

Order all positive-half generators as $\chi_1,\ldots,\chi_M$, where
$M=6N$ is a multiple of twelve. Choose the full Berezin orientation
so that

$$
 \int[\mathrm d\chi]\,
       \Theta(\chi_1\cdots\chi_M)(\chi_1\cdots\chi_M)=1.
$$

This is a real orientation choice: the reflection matrix has determinant
one in each spin block, and $M(M-1)/2$ is even. If a positive-half
polynomial has top Grassmann coefficient $p$, integration of
$\Theta(P)P$ with no action gives $|p|^2$. With independent
normalized Haar measures in the two halves it gives the squared modulus
of the positive-half integral of $p$. Hence this bare functional is
nonnegative on every sum of terms $\Theta(P)P$.

For parity-homogeneous polynomials,

$$
 (\Theta(P)P)(\Theta(Q)Q)=\Theta(QP)(QP).
$$

Thus finite sums of reflected squares are closed under multiplication.
Even and odd parts of a general insertion can be treated separately:
their cross terms have odd total Grassmann degree and integrate to zero.
The exponential of the crossing fermion term is a finite Grassmann
series, whose coefficients are nonnegative and whose factors are the
reflected squares from Section 3.

In temporal gauge a crossing plaquette is formed from a spatial link at
time zero and a spatial link at time one. For every irreducible
representation its character at the product is the sum of products of
opposite-half matrix entries. The nonnegative character coefficients
of $W_{\beta,r}$ put each such factor in the same positive cone.
Absolute uniform convergence justifies termwise Haar and Berezin
integration. The gauge factors inside the two halves, and the fermion
actions inside them, have the form $\Theta(B)B$. Explicitly, $B$ is
the product of all positive-half plaquette weights times $e^{-S_+}$,
where $S_+$ is the Majorana action restricted to that half. This is an
even Grassmann polynomial with smooth gauge coefficients; no square roots
of plaquette weights are needed.

Multiply these factors and then $\Theta(F)F$. The bare positive-cone
inequality proves the unnormalized joint reflection inequality. Taking
$F=1$ also proves nonnegative normalization for every $\kappa\geq0$.
The next section proves strict normalization in the theorem's range.

## 5. Exact strict partition-function bound

The Hermitian part of the Wilson matrix is

$$
 \frac{D_W+D_W^\dagger}{2}
 =1-\kappa\sum_{\mu=0}^3(T_\mu+T_\mu^\dagger).
$$

Each spatial covariant shift has norm one, so the three spatial
adjacency operators sum to at most six. Along an open temporal chain,
the links can be removed by unitary site changes. Its adjacency
eigenvalues are exactly $2\cos(j\pi/(N_t+1))$,
$j=1,\ldots,N_t$. Consequently, on every gauge background,

$$
 \frac{D_W+D_W^\dagger}{2}
 \geq\left[1-\kappa\left(6+2\cos\frac\pi{N_t+1}\right)\right]1.
$$

For $0\leq\kappa\leq1/8$, the bracket is at least
$(1-\cos(\pi/(N_t+1)))/4>0$. Thus every singular value of
$D_W$ is at least that bracket. Gamma-five Hermiticity makes its
determinant real. It remains nonzero on the entire interpolation from
$\kappa=0$, so the determinant and the chosen real Majorana Pfaffian
stay positive. The orientation in Section 4 gives value one at
$\kappa=0$. There are $12N$ singular values, giving

$$
 \operatorname{Pf}(CD_W)
 \geq\left[1-\kappa\left(6+2\cos\frac\pi{N_t+1}\right)\right]^{6N}>0.
$$

Let $Z_g>0$ be the pure-gauge integral of the smooth plaquette
weight. Its positivity follows from the open set of links near the
identity. Then the full normalization satisfies

$$
 \boxed{\displaystyle
 Z\geq Z_g
 \left[1-\kappa\left(6+2\cos\frac\pi{N_t+1}\right)\right]^{6N}>0.}
$$

Finiteness follows from compactness and the finite Pfaffian polynomial.
Dividing the unnormalized reflection inequality by this positive number
completes the theorem. For $\kappa<1/8$, the simpler bound
$\operatorname{Pf}(CD_W)\geq(1-8\kappa)^{6N}$ is independent of
the temporal length.

## 6. What has and has not been constructed

This is a finite four-dimensional interacting gauge-and-Majorana
regulator with exactly the target field content, a smooth strictly
admissible gauge weight, positive normalization, and a joint
link-reflection inequality. It eliminates the unsupported step of
inferring fermionic reflection positivity from the sign of a Pfaffian.

Wilson fermions break the exact chiral symmetry used in the native
Ginsparg--Wilson route. The mass must be tuned. In the free theory the
zero bare mass occurs at $\kappa=1/8$; the interacting critical value
is not identified by this proof and can lie outside its uniform
strict-Pfaffian range. No massless interacting continuum limit,
supersymmetric Ward identity, vacuum property, or one-step transfer
theorem is asserted here.

The temporal boundaries are part of the theorem. It is not a statement
about the repository's periodic-time supertrace.

The same joint theorem holds for the ordinary Wilson plaquette weight
alone, obtained by omitting the autocorrelation factor. The proof uses
only nonnegative character coefficients, continuity, and positivity near
the identity. That Wilson-Majorana route requires no admissibility
conditioning at all. It retains the same `SU(2)` global gauge group and
Majorana field content, with the same unresolved critical-mass tuning and
continuum limit. Wilson reflection positivity is an established method;
the calculation here explicitly checks its one-Majorana implementation
and its compatibility with the smooth compactly supported gauge weight.

`verify_wilson_majorana_reflection.py` checks the charge-conjugation and
crossing identities and an entire sixteen-by-sixteen reflection Gram
matrix for a two-time-site, one-color Majorana model at $\kappa=1/8$.
The matrix is verified exactly as a sum of rank-one positive squares.
The all-volume interacting assertion is proved above, not extrapolated
from that finite replay.

## Primary comparison sources and sign convention

The reflection-cone argument is the lattice-fermion method of
K. Osterwalder and E. Seiler, *Gauge field theories on a lattice*,
Annals of Physics 110 (1978) 440--471,
<https://doi.org/10.1016/0003-4916(78)90039-8>.

Y. Kikukawa and K. Usui, *Reflection Positivity of Free Overlap Fermions*,
Physical Review D 82 (2010) 114503, Section IV,
<https://arxiv.org/pdf/1005.3751>, give the Majorana reflection in their
positive-action convention as $C\gamma_0\chi$. The replacement
$\chi\mapsto\mathrm i\chi$ changes their action sign and changes
that antilinear reflection to the minus sign used here. The present
Wilson cross-plane calculation supplies the interacting adjoint proof;
the free overlap theorem is not being applied to an interacting kernel.

M. Lüscher, *Construction of a selfadjoint, strictly positive transfer
matrix for Euclidean lattice gauge theories*, Communications in
Mathematical Physics 54 (1977) 283--292,
<https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf>, discusses the
additional one-step-transfer construction for Dirac Wilson fields. That
theorem is not silently substituted for the one-Majorana link inequality
proved here.
