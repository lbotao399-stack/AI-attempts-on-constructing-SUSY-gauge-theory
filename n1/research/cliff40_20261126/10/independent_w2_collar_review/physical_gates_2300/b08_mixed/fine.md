# Wilson--Majorana: the complete physical fine block, uniform gap and locality

**24 November 2026. C01--C02 proof packet for independent review.**

The operator and averaging map below belong to the Wilson--Majorana
route. The entire compact gauge domain is included. No admissibility
cutoff, omitted source, restricted momentum sector, or inverse of the
physical massless Wilson operator is used.

## 1. One common parameter and normalization domain

Use the real adjoint representation of every \(SU(2)\) link, the full
four-component Majorana spinor, Wilson parameter one, and periodic
spatial boundary conditions. Antiperiodic temporal boundary conditions
give the positive thermal trace of the earlier transfer construction.
The argument also applies to periodic spin structure as an operator
estimate; positivity of that separate thermal functional is not claimed.
Each period used in the physical block is divisible by three.

The covariant forward shift \(T_\mu\) is unitary and includes the declared
spin boundary sign. With the Hermitian Euclidean spin matrices and
charge matrix from the existing Wilson transfer proof, put

$$
D_W=m+4-\sum_{\mu=1}^4
\left[\frac{1-\gamma_\mu}{2}T_\mu
      +\frac{1+\gamma_\mu}{2}T_\mu^\dagger\right],
\qquad
|m|\le\frac1{2592}.
\tag{1}
$$

The hopping matrix in the positive transfer construction is
\(2\kappa D_W\), where

$$
\kappa=\frac1{2(m+4)},\qquad
\frac{1296}{10369}\le\kappa\le\frac{1296}{10367}<\frac16.
\tag{2}
$$

If \(\chi_{\mathrm{hop}}\) is the field in that construction and
\(\psi=\sqrt{2\kappa}\chi_{\mathrm{hop}}\), its action becomes
\(\psi^TCD_W\psi/2\). The hopping partition function is
\((2\kappa)^{6V}\) times the partition written with
\(\mathrm d\psi/\operatorname{Pf}C\), where \(V\) is the fine
site count. Each hopping-field insertion is
\((2\kappa)^{-1/2}\) times the corresponding \(\psi\) insertion.
These constants remain part of the same regulator; no physical
normalization is silently changed.

At each rooted \(3^4\) cell use the increasing-coordinate forest paths.
Parallel transport every fine spinor along its path to the root and
sum with coefficient \(1/9\). Denote this complete average by \(Q\).
It acts trivially on spin and obeys

$$
QQ^\dagger=\mathbf1,\qquad
QC^{-1}Q^T=C^{-1},\qquad \|Q\|=1.                         \tag{3}
$$

All 81 fine site spinors occur in each row.

## 2. A covariant cell inequality on every compact gauge field

Transport the cell spinors to its root, and let their ordinary
arithmetic mean be the transported sum divided by 81.
The sum of squares splits into the variance about that mean and
81 times its squared norm. The latter is exactly the squared norm
of the corresponding row of \(Q\psi\).

The mean minimizes the sum of squared deviations, so its variance
is no larger than the sum of squared deviations from the root value.
Each root path has at most eight edges. Its telescoping difference,
followed by Cauchy--Schwarz, is at most eight times the sum of squared
covariant link differences along that path. Each edge occurs in at
most 81 such paths. Summing cells gives the full inequality

$$
\boxed{
\|\psi\|^2\le
648\sum_\mu\|(T_\mu-\mathbf1)\psi\|^2+\|Q\psi\|^2 .
}
\tag{4}
$$

Unitary parallel transport is the only property of the gauge field
used here. The argument includes all colors, spinors and lattice
momenta. The forest paths stay inside their cells, so the temporal
spin boundary condition causes no omitted boundary term.

Since shifts commute with spin matrices, (1) gives

$$
\operatorname{Re}D_W
=m\mathbf1+\frac12
\sum_\mu(T_\mu-\mathbf1)^\dagger(T_\mu-\mathbf1).
\tag{5}
$$

Define the actual fine fluctuation operator by

$$
L=D_W+Q^\dagger Q.
\tag{6}
$$

Equations (4)--(5) imply, for every complete fine spinor,

$$
\begin{aligned}
\operatorname{Re}\langle\psi,L\psi\rangle
&\ge
m\|\psi\|^2+
\frac1{1296}
\left(648\sum_\mu\|(T_\mu-\mathbf1)\psi\|^2+\|Q\psi\|^2\right)\\
&\ge\frac1{2592}\|\psi\|^2.
\end{aligned}                                                \tag{7}
$$

The same Hermitian part belongs to \(L^\dagger\). Finite-dimensional
invertibility and the lower singular-value estimate give

$$
\boxed{\|L^{-1}\|\le2592,\qquad
\|(L^\dagger)^{-1}\|\le2592.}
\tag{8}
$$

These constants are independent of gauge field, volume and the bare
mass in (1). The interval contains positive, zero and negative bare
mass. It does not identify the nonperturbative critical mass.

## 3. This is the operator in the exact physical block

Let \(\chi\) be the complete coarse Majorana field. Use the normalized
kernel

$$
\frac1{\operatorname{Pf}(3C)}
\exp\left[
-\frac32(\chi-Q\psi/\sqrt3)^TC
                  (\chi-Q\psi/\sqrt3)
\right].
\tag{9}
$$

The Berezin integral of (9) over all coarse \(\chi\) is one for
every \(\psi\) and every gauge field. Expanding its quadratic form
adds exactly \(Q^\dagger Q\) to the fine operator in (1).
Here (9) is a density relative to canonical \(\mathrm d\chi\).
Equivalently, with the oriented measure
\(\mathrm d_C\chi=\mathrm d\chi/\operatorname{Pf}C_{\mathrm{coarse}}\),
its scalar normalization is \(3^{-6V_c}\). Indeed
\[
\frac{\mathrm d\chi}{\operatorname{Pf}(3C_{\mathrm{coarse}})}
=3^{-6V_c}\mathrm d_C\chi.
\]
With \(G=L^{-1}\), its exact coarse quadratic matrix is

$$
D_{\mathrm{out}}=3\mathbf1-3QGQ^\dagger.
\tag{10}
$$

The conditional fine mean and covariance are respectively

$$
\sqrt3\,GQ^\dagger\chi,\qquad GC^{-1}.                      \tag{11}
$$

Every fine variable is integrated with this full-rank covariance;
every coarse variable is retained. The fine determinant multiplier,
with its exact finite-dimensional normalization, is treated in
[determinant_local_norm.md](determinant_local_norm.md), and every
source coefficient in [source_module.md](source_module.md).
Neither (10) nor either proof requires \(D_W^{-1}\) or
\(D_{\mathrm{out}}^{-1}\).

## 4. A common complex chart without changing the real measure

Write a link variation as
\(U_e(z)=\exp(z_e)U_e\), with \(z_e\) in the complexified Lie
algebra and its Euclidean Pauli norm at most \(R_0\). At complex
parameters the continued adjoint transport is the algebraic inverse,
not the conjugate transpose. Denote the corresponding continuation
of \(Q^\dagger\) by \(Q^\sharp\). The identity \(QQ^\sharp=\mathbf1\)
continues exactly.

Put

$$
M=2592,\qquad R_0=\frac1{1024M}.
\tag{12}
$$

The adjoint Lie-algebra operator has norm at most twice that Pauli
norm. A path in \(Q\) has at most eight factors; a path in
\(Q^\sharp Q\) has at most sixteen. Matrix exponential series and
the row/column bound give

$$
\|L(z)-L(0)\|
\le8(e^{2R_0}-1)+(e^{32R_0}-1)
\le96R_0=\frac3{32M}.
\tag{13}
$$

Consequently \(G(z)\) exists and

$$
\|G(z)\|\le\frac{32M}{29}<2M.                              \tag{14}
$$

This is an analytic neighborhood of every original compact gauge
configuration. It does not remove any real configuration.

## 5. Exponentially weighted inverse and trace ideals

Use fine-lattice graph distance. The hopping operator has range one.
The averaging product has range at most eight and row/column kernel
sum at most one at real links, at most two in (12).
The hopping row sum is at most eight at real links, at most sixteen
in that chart.

For any real one-Lipschitz site function \(f\), conjugation by
\(e^{\lambda f}\) therefore changes \(L(z)\) by at most

$$
16(e^\lambda-1)+2(e^{8\lambda}-1)\le64\lambda.
\tag{15}
$$

Choose once

$$
\lambda=\frac1{512M}.
\tag{16}
$$

The product of (15) with the inverse bound \(2M\) is at most \(1/4\).
Thus the conjugated inverse is bounded by \(8M/3<4M\).
For arbitrary sets of fine sites \(A,B\),

$$
\|\mathbf1_A G(z)\mathbf1_B\|
\le4M e^{-\lambda\operatorname{dist}(A,B)}.
\tag{17}
$$

The characteristic functions in (17) localize a matrix estimate;
they do not define a modified integration or remove any mode.

Each site carries twelve complete spin/color entries. Hence

$$
\|\mathbf1_A G(z)\mathbf1_B\|_{\mathrm{HS}}
\le4M\sqrt{12\min(|A|,|B|)}
     e^{-\lambda\operatorname{dist}(A,B)}.                 \tag{18}
$$

A single original link variation of \(L\) is supported in at most
82 sites: its origin cell plus, if necessary, the endpoint of that
link outside the cell. Its rank is at most \(984\).
The averaging map varies only in its actual rooted cell.
Every mixed derivative is zero unless its link arguments occur
in the same local hopping or averaging expression.

For \(n\ge1\) link derivatives in unit Euclidean Pauli directions,
the actual product/exponential rules give the sufficient bounds

$$
\|\partial^n Q\|,\|\partial^n Q^\sharp\|
\le2\,16^n,\qquad
\|\partial^n L\|
\le2(2^{n+1}+32^n).
\tag{19}
$$

These include repeated-link derivatives and all derivatives of the
nonlinear forest transport. The factors \(16^n\) and \(32^n\)
count insertion positions along the paths and the adjoint
generator bound; no derivative of \(Q\) is dropped.

Combining (18)--(19) proves all required finite trace ideals.
For example, separated single-link responses have

$$
\left|
\operatorname{Tr}\left[
G(\partial_eL)G(\partial_fL)
\right]\right|
\le
984(4M)^2
\|\partial_eL\|\,\|\partial_fL\|\,
e^{-2\lambda\operatorname{dist}(A_e,A_f)}.
\tag{20}
$$

Every coincident response is finite as well, with its rank cost
shown explicitly. Higher products are bounded either by the same
local rank and operator norms or by the all-order kernel algebra
in the determinant proof. There is no continuum trace divergence
and no unlisted heat subtraction in this finite-matrix scheme.

## 6. Completion scope

Equations (7)--(11) establish C01 for the actual first physical
three-to-one Wilson--Majorana block, on its entire compact
integration domain. Equations (13)--(20) establish the C02
weighted inverse, averaging derivatives and local trace ideals
on one common volume-independent neighborhood.

This does not establish an interacting massless trajectory,
a physical gluino gap, supersymmetry restoration, or a uniform
multiscale induction. Those are separate milestones.
