# Independent scope review of the joint density norm

**Decision: the revised theorem meets unchanged C10 for `native_original` and
`native_corners`, separately, at the one-point norm-and-operator scope.** It
does not complete C07, C11, C12, or a scale induction. The unconditional density
theorem is substantive; the local polymer theorem is a conditional companion
whose smallness hypothesis is not established for the native massless input.

Reviewed `joint_density_norm.md`, `verify_joint_density_norm.py`, and C10–C12 in
`stage25-work/n1/milestones/ledger.json`. The physical kernel and source scaling
were checked against `n1/physical_gluino_block.md` Section 5; the exact native
input and gapped heat bounds against `n1/fermion_refinement.md` Sections 2–4 and
the arbitrary source formula in `n1/gluino_source_mass_endpoint.md` Section 1.

## 1. The unchanged acceptance conditions

| C10 condition | Evidence and scope |
|---|---|
| Explicit norm for joint densities, local sources, and every generated even degree | Sections 2–3 define the complete exterior decomposition norm, gauge supremum, finite-source costs, and the extensive envelope. Section 5 defines a separate norm retaining complete spatial gauge support. All degrees remain present. |
| Product, contraction, conditional integration, and physical rescaling estimates | Equation (9) is an unconditional product bound; (10)–(11) give the full Gaussian bound; (12h) is the actual normalized-kernel/unnormalized-density identity; (13a) gives a dimension-independent norm-one block map; (27) gives the exact retained-source scaling in its stated compatible Hilbert norm. The local companion has the explicit hypotheses of (18), (21), and (24). |
| Compatibility with zero vacuum coefficients, singular physical propagators, and full coarse image | No physical vacuum coefficient is divided out. Only the gapped fine inverse enters continuum source costs. Every coarse link argument remains; original admissibility is an input indicator, not an imposed coarse cutoff. |

This conclusion uses the printed acceptance criteria. It must not be reported
as the construction of a critical local induction neighborhood containing the
actual native massless trajectory. That stronger property is explicitly absent.

## 2. Why the unconditional theorem is more than finite-dimensional boundedness

The norm is fixed before the block map: it is the projective exterior norm built
from complete Hilbert spinor-color rows and explicitly weighted independent
external sources. The infimum is over decompositions of an exterior form, not
over physical density representations or preimages under integration. The local
activity representation is additional data and is not hidden in an infimum.
Thus contractivity is proved in an independently specified norm.

For any set of complete rows, orthogonalization writes its row map as a square
matrix times a coisometry. The square matrix determinant is bounded by the
product of the row norms. Compression of a covariance of norm at most \(M\)
still has norm at most \(M\); its Pfaffian is bounded by \(M^k\) for \(2k\)
rows. Congruence proves the required factorial-free bound. Summing contracted
subsets then gives equation (10), including every fermion degree.

For the actual physical kernel, the retained mean has norm \(1/\sqrt3\), while
the complete conditional covariance has positive scalar factors between
\(1/3\) and \(1/2\), before multiplication by charge conjugation. Every old
field remains. Therefore

\[
\frac2{\sqrt3}+\frac1{\sqrt2}<2
\]

permits the same radius two on input and output at every step. The contraction
constant has no dependence on the number of sites or the highest generated
degree. No massless physical inverse is estimated in this argument.

The reference contact Gaussian is exactly invariant under the existing physical
kernel, with the normalized Pfaffians in (12h). It is a change of representation
of the full density; the native quadratic action is retained in full relative
to that reference. It is not a replacement of the native covariance.

## 3. The actual native input and physical sources are included

The identity
\(D+D^\dagger=D^\dagger D\) gives
\((D-1)^\dagger(D-1)=1\) and \(\|D-2\|\le2\), including at physical Dirac
zeros. It follows directly from the gapped factorization and does not require
physical invertibility. The complete \(12V\)-dimensional skew quadratic form
therefore has trace norm at most \(24V\). Its exact terminating exponential
obeys the product bound in (12a). Combining this with the gapped heat bound and
nonnegativity of either native gauge action gives

\[
\|F_\Lambda\|_{2,\rho}\le e^{(c_W+48)V}.
\]

The smooth continuum source generating factor retains both its conditional mean
and its conditional fine covariance. Equation (12e) bounds every one of its
coefficients using only the gapped inverse. It displays the norms of the actual
test rows and source radii; it does not claim a cutoff-independent cost when
those rows or the number of inserted sources grow. A fixed polynomial insertion
has its separate multiplicative norm cost. Final Gaussian and Haar integration
also have norm at most one, giving (13b) for complete source coefficients,
including saturated coefficients with zero vacuum amplitude.

The physical conditional gauge map is correctly distinguished from a normalized
physical conditional probability. Solving the last link on each ordered coarse
path has unit Haar Jacobian. The 320 free links per rooted cell give the product
reference fibers. The original indicator, full gauge exponential, heat weight,
and Grassmann density remain in the integrand. Cross-cell physical interactions
are consequently retained, even though the reference integration factors.

## 4. Physical source radius correction and local companion

The initial revised draft stated the retained-source scaling with an ambiguous
source norm: arbitrary unequal external-source weights are not controlled just
by the Hilbert coisometry identity. This was raised during review and corrected.
Equation (27) now uses one common Hilbert radius on the complete retained-source
spinor. Independent original marked sources retain their own weights. With that
explicit convention the composed row map has norm at most one and the factor
\(3^{-jr/2}\) follows for homogeneous retained-source degree \(r\). Arbitrary
incompatible per-site radii require their actual induced map norm, as the final
text states.

The exact connected-family identities for multiplication and reblocking are
valid before any smallness estimate. Their bounds follow by marked spanning-tree
majorants. A coarse cell has 81 fine sites, so the quantitative local theorem
requires \(81\epsilon\le\tau\) and incurs the actual factor 81. The marked
source itself need not be small; only the unmarked background does. The support
convention includes both endpoints of every gauge-link argument, so the bound
does not discard gauge dependence.

These estimates do not put the massless native Gaussian into the small-activity
neighborhood of the contact reference. Its quadratic density stays in the
unconditional domain. Using the local theorem on the actual native input still
requires a valid local representation and the stated smallness bound, or a
separate treatment of large activities. The final draft makes this limitation
explicit.

## 5. The extensive loss is real and remains unpaid

The block map is contractive in the unweighted density norm, but
\(V=81V_{\rm coarse}\). Thus the displayed extensive envelope transforms as

\[
\kappa\longmapsto81\kappa,
\qquad\kappa_j=81^j\kappa_0.
\]

Its bound remembers the complete initial ultraviolet volume. It does not give
a bound on normalized physical correlation functions or a useful uniform limit
at fixed final physical volume. C11–C12 still require a local domain adapted to
the massless quadratic and weak-coupling gauge backgrounds, actual nonlinear
gauge integration estimates, and source-weighted control outside the good-field
region. The covariance determining the logarithmic four-gluino vertex remains
under its own physical or lifted law; reference-fiber factorization supplies no
mixing estimate and no C07 credit.

The two native routes satisfy the same norm hypotheses with their own complete
nonnegative gauge-action factors. No normalized expectation or symmetry is
transferred between them. The Wilson route has a different kernel and receives
no completion claim from this theorem.

## 6. Independently executed certificate

I ran `verify_joint_density_norm.py`. It passed all 16 monomials of its complete
finite Gaussian model, 233 formal reblocking coefficients, 1,156 colored-product
coefficients, and the ordered noncommutative quaternion-group Haar-fiber check.
The Gaussian example has a zero vacuum coefficient and a surviving saturated
source. The gauge example explicitly exhibits nonzero covariance after adding
a cross-cell physical weight, so it does not identify reference independence
with physical mixing. These finite checks support the algebra; the uniform
estimates are the analytic arguments reviewed above.

**Recommended ledger scope:** complete C10 for each native route with the full
unconditional density/operator theorem, exact source scaling, explicit extensive
loss, and conditional local companion as the closure evidence. Preserve all
massless critical-domain, physical normalization, mixing, and induction gaps in
the downstream milestones. No weight or acceptance criterion needs changing.
