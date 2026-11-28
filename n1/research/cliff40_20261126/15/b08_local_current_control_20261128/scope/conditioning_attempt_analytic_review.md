# Distinct analytic review of physical electric and magnetic independence

28 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Author: ChatGPT, GPT-6 Astra Pro, `/root/physical_current`.
Input: `201720ebb3bd51c92b7aa53740ef96082a27a7e5`, Issue 149,
task `cliff40-15`, PR 166.

**Accept the analytic extension at its stated finite-parameter scope.**
The reviewed `../physical_current/conditioning_attempt.md` has SHA256
`dbe22ac259c52af4731f5d6241a6aa8a436ddf8503d25c197926b381d4839c28`.
This review adds zero primary finite checks and makes no score claim.
It is distinct internal AI review, not external human refereeing or formal
verification. I did not author the extension or its physical witness.
The author's disclosure that `/root` supplied the positive-matrix
obstruction is retained.

## 1. Physical independence

The pinned faithfulness theorem supplies the full coherent source-map
isomorphism, common outer factors, exact electric first-order expression,
and smoothing-injectivity argument. Its argument applies to any scalar
linear combination of the two complete marked columns: the middle
expression remains first order with smooth equivariant coefficients and
has a formal adjoint on smooth physical sections. No inverse transfer or
identity of unaveraged gauge kernels is needed.

Commuting that middle expression with the inherited invariant plaquette
trace removes the magnetic multiplication and the coefficient-derivative
terms. The inherited nonzero physical electric commutator therefore
forces the electric scalar coefficient to vanish. This uses the complete
source and the actual physical Hilbert space, not unrestricted colored
test functions.

I checked the new magnetic witness against the four original clover
paths. At the site one step in direction two, the first three leaves in
plane (1,2) meet only identity links. The fourth first returns to the
origin, traverses its direction-one link, and otherwise meets identity
links. Their ordered products are exactly

\[
(I,I,I,i\sigma_3).
\]

The direction-one link at two steps in direction three lies outside these
paths. Every plane (1,3) leaf at this site has second coordinate one and
meets neither nonidentity link; plane (2,3) uses only identity links.
Consequently the original normalization gives

\[
F_{12}(e_2)=\frac18\bigl(i\sigma_3-(-i\sigma_3)\bigr)
=\frac{i\sigma_3}{4}=-\frac12T_3,
\qquad F_{13}(e_2)=F_{23}(e_2)=0,
\]

\[
\left(-\frac12\gamma_1\gamma_2\right)^\dagger
\left(-\frac12\gamma_1\gamma_2\right)=\frac14I_4.
\]

The other site/color terms use distinct original Grassmann variables,
so they cannot cancel this nonzero full-spinor coefficient. The complete
coherent source-map isomorphism makes the magnetic multiplication
nonzero at this configuration for every admitted mass.

The configuration is exactly the pinned physical witness: the remaining
identity-link graph has a spanning tree, while the two noncommuting
based loop axes leave only the center as stabilizer. The center acts
trivially on the adjoint Fock space. The inherited smooth local frame
construction therefore realizes arbitrary Fock values as smooth
physical sections near the configuration. Continuity makes a nonzero
matrix value detectable on an open set of positive Haar measure.
The magnetic coefficient must consequently vanish as well. This proves
independence of the actual complete electric and magnetic columns on
the stated cap. Replacing the magnetic column by the full current is an
invertible change of those two columns and preserves independence.

## 2. Strict Gram positivity and its limits

For each scalar combination, the thermal form is the sum over all four
spinor outputs of squared Hilbert–Schmidt norms after multiplication by
the indicated positive transfer powers. At the admitted times those
powers are injective and have dense range. A zero thermal norm thus
forces the bounded marked combination to vanish. The proved independence
gives strict positive definiteness of the complete two-by-two Gram at
each admitted finite parameter. This supplies no numerical or
cutoff-uniform lower bound.

The distinction from the original two gamma readouts is correct.
The displayed positive matrix has first leading minor one and
determinant one, while its first-column pairing with the sum is exactly
\(1-1=0\). Strict independence therefore cannot by itself establish
the required mixed electric/full-current response, and differentiation
in time supplies no missing lower bound.

The complete six-mode auxiliary observation is also correct. Keeping
the source coefficients of the pinned canonical example and giving
all six modes rate two preserves independence, since the two different
coefficient pairs have determinant

\[
\frac23\frac58-\frac13\frac38=\frac7{24}>0.
\]

Each complete linear Majorana term changes occupation by one. Its
absolute transfer-energy difference is therefore exactly \(\log2\),
including both creation and annihilation rows and all other mode
occupations. The marked outer transfer factors are invertible in this
finite auxiliary algebra and preserve these conclusions. This is a
logical obstruction to inferring energy spread from independence,
not an evaluation or counterexample for the Wilson integral.

The extension correctly leaves the possible single-energy physical
operator identity unresolved. It proves neither a four-time variance
lower margin nor a lower margin for the original electric-response
pair on the independent numerator-search domain. B08.2.2.2 therefore
remains open without importing the later root or trajectory obligations
as extra acceptance clauses.

## 3. Provenance and verification boundary

I read the extension and all relevant pinned arguments in the four
declared sources. Their exact byte counts, SHA256 values and Git blobs
match the nontruncated live input tree; the adjacent snapshot records
those matches and the frozen note. The explicit clover and Clifford
computations above are analytic review, with no new finite verifier,
primary check count, score increment or modification of the previously
frozen core proofs and verifiers. The packet's primary total stays 81.
