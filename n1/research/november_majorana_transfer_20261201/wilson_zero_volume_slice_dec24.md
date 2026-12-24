# Recovering the bounded physical slice algebra from the original Majorana insertions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, C18, D04.2, D07.2, D08 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [infinite §1](wilson_zero_volume_infinite_dec24.md) and
[odd §2](wilson_zero_volume_odd_dec24.md)
through **421b70aa2a4f6628b0b87f193417c0d5db15c332**.

## 1. Inverting the local row map in norm

Use the bounded physical algebra in
[source transfer §7](signed_pressure_dec12_inputs/source_transfer_theorem.md).
It is the gauge invariant part of the norm completion of
finite spatial link functions and finite polynomials in
canonical creation and annihilation operators. The functions
here are continuous. For local elements take supremum in
the links and the full canonical operator norm. This bounds
also the physical norm after gauge projection. Large enough
finite boxes contain each fixed local support. Norm estimates
on these boxes below mean estimates uniform once a fixed
finite approximation fits.

At one time use the exact relative map of source transfer
(8)–(9) with the original canonical normalization
[balanced row (1)](wilson_joint_odd_blocks_dec14.md),
blob **cc6dac600abbedcea6c5fbd9a239033720b0cbf2**.
In the spatial centering its lower linear rows are
$F^{-1/2}c F^{1/2}$ and its upper rows, undoing the
two-spinor $\epsilon$, are their adjoints. Here
$F=F_m^{\rm can}$. The conversion
$\lambda=\sqrt{2\kappa}\,\chi$ cancels the factor
$(2\kappa)^{-1/2}$ in the row, $2\kappa=1/(4+m)$.
There is no determinant left over in this relative map.

Stack the coefficient rows of the two lists in that order
on the column of canonical annihilators and creators.
Write $J$ for this square one-particle matrix. Its rows are
the annihilation rows of $S^{-1/2}$ and the creation rows
of $S^{1/2}$ in source transfer (13)–(15). The matrices
$S,S^{-1}$ have volume-uniform norm bounds and are uniform
norm limits of finite-range matrix polynomials in spatial
links. Indeed the factors there use just the spatial
one-body matrix $B_m$, its inverse and the local skew
pairing. The spectrum of $B_m$ is in $[1+m,7+m]$.
Approximate its inverse by polynomials on that interval
and use the bounded triangular factors in (13). Then
approximate the positive and negative square roots of
$S$ by polynomials on its common positive spectral interval.
All component rules in these polynomials are the same
on large tori and the infinite lattice.

The matrix $J$ has a uniformly bounded inverse, also
approximable in this way. Indeed the scalar anticommutator
of two linear operators with the adjoint on the second
is the Hermitian Gram matrix of their coefficient rows.
In the frame of balanced row (1) the lists are
$B_m^{-1/2} c$ and their adjoints. Both lists change by
one common unitary conjugation in returning to the spatial
centering. Therefore
$$
          JJ^\dagger=
          \begin{pmatrix}B_m^{-1}&0\\0&(B_m^{-1})^T\end{pmatrix},
      \qquad
          J^{-1}=J^\dagger
          \begin{pmatrix}B_m&0\\0&B_m^T\end{pmatrix}.              \tag{1}
$$
For the second equality first work on finite tori where
the matrix is square. Both inverse identities pass on
finite support to the infinite lattice by the uniform
finite-range approximations. Equivalently extend these
local polynomial formulas and use a dense set of finite
vectors. The canonical anticommutation relations bound the
operator error of approximating one row by its Euclidean
coefficient error.

Consequently at a fixed time every local physical operator
is a uniform norm limit of **linear combinations of images**
of finite gauge-invariant spatial Grassmann polynomials
with local continuous link coefficients. To see this,
approximate each canonical row by a finite combination of
the two lists, using the finite-range approximants to (1).
For a fixed product of rows telescope in the original order.
Reorder the resulting products by moving the lower rows
to the left with their permutation signs, retaining every
scalar anticommutator of (1). These scalars have uniform
local polynomial approximations by the same functional
calculus. Each remaining ordered product of lower and
then upper rows is precisely the image of the corresponding
joint Grassmann monomial by (8)–(9), with its upper spin
matrices undone. The empty product is allowed. Average over
the gauge group at all endpoints in each finite approximant.
Equivariance of the coherent map and isometry of the group
action preserve the error bound and give the required
invariance. Projection to definite fermion parity works
likewise. In reverse, the images of all these local
insertions are elements of the completed algebra by the
same approximations to $S^{\pm1/2}$. No equation here makes
the coherent map multiplicative on unsorted products.

## 2. A common subsequence including time zero

Take the same limit of links at fixed spacing as in infinite
§1, $0\le m\le1/2592$. Every ordered integer-time correlation
of elements of this **whole** physical algebra converges in
the original thermal traces on that subsequence. No additional
selection over the canonical operators is necessary.

Indeed first combine all operators at the same time by
canonical composition for the proposed time-zero algebra.
Approximate each resulting element as in §1. At distinct
times the images have the exact ordered trace formula (23)
of source transfer. In the original link law their
expectation is the Wick sum with inverse $G C^{-1}$ in
field order, using the finite Wilson inverse before taking
the limit. The ordered signs are those of the original
negative Majorana exponent. Products with arbitrary bounded
local gauge coefficients pass by infinite §1. At coincident
times **original** Grassmann readings are first mapped jointly,
as in source transfer (4). They too are covered. The
Schatten bound (24) on the physical trace is the product
of operator norms and permits removal of all approximations
by telescoping. For elements of the completion the same
estimate defines the readings by norm limits. In particular
all masses and all time-zero contacts in this passage come
from one thermal sequence.

In positive time use adjoints and reverse the ordered word
when reflecting it. For a single original slice image this
is precisely the reflected Grassmann polynomial by source
transfer §2. The construction in the next note allows a
gap of zero under **canonical composition**. A reflected
pair with a strictly positive gap agrees directly with
the physical source integral. The common limiting link
law therefore determines the bounded slice correlations
in both conventions without identifying the two distinct
coincidence prescriptions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
