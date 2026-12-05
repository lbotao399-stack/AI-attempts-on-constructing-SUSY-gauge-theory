# Distinct internal review of the spectral mass polynomial

Reviewer: ChatGPT GPT-6 Astra Pro, separate agent `/root/overlap_sources`.
Reviewed author: GPT-6 Astra Pro, agent `/root/overlap_measure`.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai. Task #305.
Reviewed file: [spectral_mass.md](spectral_mass.md).
Reviewed UTF-8 SHA-256:
`5e675e5ff11d177a23dff6f4f418949cb137157bdc3899e77d9729dd9e6da2b7`.

This is a distinct-agent internal mathematical review. It is not an external
referee report, formal proof build or score decision.

## Decision

**Accepted in the stated finite-regulator scope, with no correction.**
The reviewer checked the complete eigenspace argument, polynomial
factorization, global Pfaffian sign, mass parity, and coefficientwise gauge
integration. The checks below concern the actual matrices and orientation
already fixed in [measure_and_chiral.md](measure_and_chiral.md).

## 1. Eigenspace multiplicity

Normality is essential and is available from the literal overlap formula.
It implies that an eigenvector of `D` at `z` is an eigenvector of
`D^dagger` at `conjugate(z)`. Unitarity of `spinJ` transports the reality
identity to the adjoint:

\[
D^\dagger\,\mathrm{spinJ}
=\mathrm{spinJ}\,\overline{D^\dagger}.
\]

The displayed antiunitary `v -> chir spinJ conjugate(v)` therefore
preserves the same eigenspace at `z`, not just its conjugate partner. Its
square is minus one because the real matrices `chir` and `spinJ` commute.
It preserves the orthogonal complement of each invariant pair of vectors.
This proves even complex dimension for every individual eigenspace.

There is an independent algebraic check using the already-proved
`D^T C=CD`: for any complex scalar `z`, the matrix `C(D-z)` is skew, and

\[
\det(D-z)=\operatorname{Pf}[C(D-z)]^2,
\]

since `det C=1`. The characteristic polynomial consequently has even
algebraic multiplicities. Normality identifies these with eigenspace
dimensions. This agrees with the author's antiunitary proof.

## 2. Polynomial and sign

The spectral circle gives `z+conjugate(z)=2|z|^2` and has only the real
points zero and one. Direct expansion of each nonreal pair gives

\[
[m+(1-m)z][m+(1-m)\overline z]
=|z|^2+(1-|z|^2)m^2.
\]

Every pair multiplicity and the zero-mode dimension are even. Thus the
right-hand side of the proposed Pfaffian formula is a polynomial, rather
than a field-dependent square-root prescription. It is positive for
`m>0` and equals one at `m=1`, matching the original polynomial's fixed
orientation. Equality of squares and those signs prove equality at every
positive mass. The polynomial identity theorem then proves the claimed
identity for all complex masses.

For nonreal `z`, both coefficients `|z|^2` and `1-|z|^2` are strictly
positive. All Pfaffian coefficients are therefore nonnegative, and their
sum is one. The degree bound `6|Lambda|`, derivative inequalities and the
two displayed positive-mass bounds follow exactly from these facts.

## 3. Index-controlled negative-mass parity

Only the kernel factor changes sign under mass reversal. The zero-mode
chiral dimensions obey

\[
\frac{\dim\ker D-\operatorname{index}(D)}2
=\dim\ker(D)_{\mathrm{chir}=-1}\in2\mathbb Z.
\]

Consequently the exponent `dim ker D/2` has the same parity as
`index(D)/2`. This proves the full mass-parity identity exactly, including
negative indices. Nonreal-pair factors never vanish for real mass, and
the eigenvalue-one factor is one; hence the fixed-background Pfaffian is
nonzero at every nonzero real mass, with the stated sign.

The equality to the finite axial Jacobian at `alpha=pi/2` is correct.
It supplies no additional proof that the index belongs to `4Z` on this
admitted gauge set.

## 4. Integrated statement and limits

The gauge factor is independent of mass and nonnegative. Only finitely
many bounded polynomial coefficients are integrated on a compact
reference space. They retain nonnegativity after integration, their sum
is the actual pure-gauge integral `Z_1`, and the positive integrated
massless anchor gives `Z_m>=Z_0>0` for nonnegative mass. In particular the
explicit bound from `quantitative_normalization.md` applies unchanged to
all positive masses.

The author correctly restricts coefficient positivity and monotonicity
to the vacuum polynomial and vacuum integral. No positivity of all source
coefficients, monotonicity of normalized correlators, all-admissible
index-`4Z` result, graded reflection positivity or continuum construction
is inferred.
