# Independent AI review of the complete first-block curvature gap

25 November 2026. Reviewer: GPT-6 Astra Pro, source-audit agent.
Human operator: Li Botao. Reviewed:
[wilson_cell_gap.md, sections 1--4](../closure/wilson_cell_gap.md).
The reviewer did not author the cell-spectrum, curvature-perturbation,
or mean-shift derivation. This is an AI scope review, not external
human refereeing or formal verification.

The reviewer supplied the starting inverse-locality corollary and the
separate improved repeated-free-family argument. Those contributions
are **excluded from this independent acceptance** and require another
reviewer. Executing their finite checks below does not alter that
attribution.

## 1. Full-field form and exact constant mode

For the original Wilson matrix the Hermitian part is exactly the
signed scalar mass plus one half the sum of the covariant edge
squares. This identity keeps all four spinors and three adjoint
colors. The original temporal spin sign is part of the edge shift.

Dropping the inter-cell edge squares is a legitimate quadratic-form
lower bound. It does not change the original action or remove a
temporal seam. The cell-local forest gauge is exactly the forest
already defining Q, so \(Q^\dagger Q\) becomes the full constant
projection on the 81 sites. No global small-link gauge is assumed.

The one-dimensional free internal form has eigenvalues
\(0,1/2,3/2\). Tensoring the four complete eigenvector lists gives
exactly one constant spatial vector and lower bound \(1/2\) on its
entire orthogonal complement. Spin and color remain tensor identity
factors. Adding the constant projection produces

\[
 \operatorname{Re}L\ge(m+1/2)1+(1/2)Q^\dagger Q
\]

at an adjoint-flat cell. This is a lifted conditional gap, not a
gap of the physical Wilson operator.

## 2. Curvature error and arbitrary holonomies

For an internal edge at r in direction mu, the added final step
must pass exactly \(\sum_{\nu>\mu}r_\nu\) later-coordinate steps in
the increasing-coordinate root word. Each swap inserts one internal
plaquette conjugated by a unitary path. The adjoint chord bound
therefore telescopes with no commutativity assumption. The same
higher-coordinate count applies at both incident endpoints of an
edge in direction mu.

Each hopping error has its correct factor one half. Its complete
block row sum is bounded by one half of delta times

\[
 \sum_{\mu=0}^3(1+\mathbf1_{r_\mu=1})
                     \sum_{\nu>\mu}r_\nu.
\]

The maximum is exactly twenty, at \((1,1,2,2)\). The error matrix is
Hermitian, so the column bound is the same. The block Schur bound
is therefore \(10\delta\). The resulting full inequality

\[
 \operatorname{Re}L\ge(m+1/2-10\delta)1+(1/2)Q^\dagger Q
\]

is valid with the stated intrinsic within-cell curvature condition.
Boundary plaquettes and arbitrary compact holonomies are not used
to obtain that condition. In particular there is no hidden
replacement of the full compact field by globally small links.

On \(|m|+10\delta\le1/4\), the lower bound is at least \(1/4\).
Accretivity implies \(\|L\psi\|\ge\|\psi\|/4\); finite-dimensional
invertibility then gives \(\|L^{-1}\|\le4\) for the complete nonnormal
matrix. No Hermitian diagonalization of L is required.

## 3. Mean and full conditional source coefficients

For \(u=GQ^\dagger\phi\), the exact equation \(Lu=Q^\dagger\phi\)
gives the author's quadratic inequality involving \(\|u\|\) and
\(\|Qu\|\). Completing its real square gives

\[
 \|GQ^\dagger\|\le(1+2m-20\delta)^{-1/2}.
\]

The physical mean contains the original extra factor \(\sqrt3\);
the author retains it. The bound is not a contraction below one
in the complete coefficient-row norm.

The source identity keeps the original fine Pfaffian, the retained
quadratic form, the linear mean term, and the complete quadratic
source contact. The normalized conditional coefficient of \(2n\)
fine rows is a full skew minor of \(GC^{-1}\). Polar factorization
and the Gram determinant bound yield
\(\|G\|^n\prod_i\|F_i\|\), with no pairing factorial. This is a
valid bound for every available source degree. It neither replaces
the full physical Pfaffian by this lifted one nor bounds the
physical signed partition normalization.

## 4. Finite execution and decision

Executed independently:

    python3 -I -B n1/research/critical_closure_20261125/closure/verify_wilson_cell_gap.py

PASS: all 81 tensor modes, 6,561 eigenvector equations, 6,561
orthogonality checks, 216 internal edge paths, 324 exact
non-Abelian plaquette swaps and all 81 curvature row budgets.
The verifier also checks the separate complex/locality arithmetic;
that part remains outside this reviewer's independent acceptance.
The analytic proof, rather than the finite enumeration alone,
supplies the all-volume and all-field scope under the stated
curvature assumption.

**Decision:** accept sections 1--4 as a bounded first-Wilson-step
gap and full conditional-source result. The actual later effective
operator is not automatically the original Wilson stencil. The
full physical source normalization, compensated interaction norm,
and every next-input condition remain separate. No C14 or C15
completion or score increase follows from this review.
