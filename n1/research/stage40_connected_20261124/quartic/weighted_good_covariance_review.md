# Independent AI review of weighted GOOD covariance

**24 November 2026. Human operator: Li Botao. Reviewer: GPT-6 Astra Pro,
extraction agent, separate from the quartic proof author. Task: Issue 27.**

Reviewed file: [weighted_good_covariance.md](weighted_good_covariance.md).
Input worktree tree: `88ccfdc08aab1e080fe1f1dc3e4a54d1b597283d`.

**Decision: accept the complete nonlinear cut-GOOD covariance theorem
and its finite-positive-coupling retained quartic consequence at their
stated scope.** The complete compact extension remains a separate theorem.
This is a separately attributed AI review, not external human refereeing
or a formal proof certificate.

## Boundary domain and covariance identity

The reviewer independently retrieved Dorian Le Peutrec's primary
[author-hosted February 22, 2017 manuscript](https://www.math.sciences.univ-nantes.fr/~lepeutrec/fr/Recherche_files/Brascamp-Lieb-Bdy-2.pdf)
and checked Theorem 1.1, equation (2.13), and equation (4.8). The normal
boundary realization has the positive shape term used in the proof.
On a ball, its value on the tangent three-vector is its squared norm
divided by the radius. There is no adverse normal derivative of the
potential in that normal boundary realization.

The product domain is treated by a product form core, not by asserting
that a manifold-with-smooth-boundary theorem directly covers its corners.
Integration on each ball and Fubini give the displayed face terms.
Their intersections have zero face measure. The weighted first-order
form domains are equivalent at each finite volume because the potential
and its first derivatives are bounded on the compact product. This
equivalence need not have volume-uniform constants: it establishes the
domain and intertwining, while the subsequent uniform estimates follow
directly from the displayed coercive form.

The closed gradient, its weighted divergence, and the scalar Neumann
Poisson solution give the covariance representation in equation (5).
The observables themselves need no boundary condition. For complex
observables, conjugating the first Hilbert-space argument gives the
bilinear covariance used by the Majorana coefficient identity.

Multiplying every component of one link's three-vector by the same
spatial constant preserves its zero normal component and tangential
Robin condition. On a different ball face it preserves the corresponding
normal derivative condition. It commutes with the scalar differential
part. Only the Hessian multiplication operator contributes to the
commutator. Its row and column norm is bounded by the hypothesis in
equation (2), giving the inverse bound `2/c` and the exponential block
decay in equation (7). All field coordinates remain in the inverse.

## Actual nonlinear hypotheses and constants

The reviewer checked the imported physical-ball convexity theorem and
the uniform regional Dirichlet fine-Pfaffian extension. All forest edges
and averages remain, so the same fine gap and full derivative ranks
apply to a regional block.

For the gauge Hessian, the support contains at most

\[
 81\cdot732=59292<244^2

\]

scalar coordinates per row. Its operator norm at the vacuum is at most
`217/9<25`. The scalar row sum is therefore less than `25*244=6100`,
and the explicitly bounded nonlinear remainder fits the chosen 6400.
Fine-anchor separation is at most twenty. The argument uses finite
support and a Euclidean row bound; it does not incorrectly infer an
entrywise bound from deletion of positive Hessian summands.

For the fine Pfaffian, converting a full three-by-three block row to
scalar entries costs at most three. Changing the geometric decay from
`2 lambda` to `lambda` costs at most sixteen in four dimensions.
Thus `48 g^2 A_2` in equation (14) includes every orientation and color
coordinate. The Haar logarithm is on-site and has zero spatial
commutator.

The exact arithmetic is

\[
 6979584000=1024000\cdot6816,
 \qquad
 \frac{6400\cdot40}{6979584000}=\frac1{4\cdot6816}.

\]

Also `alpha<=lambda/192`; with `g^2 A_2<=1/13632`, the Pfaffian
commutator costs at most `c/4`. The total is at most `c/2` with
`c=1/6816`. Thus the displayed positive spatial exponent and constant
13632 are verified under exactly the stated nonempty coupling domain.

## Complete finite-coupling quartic

The response estimate differentiates the complete
`3-3 Q L^(-1) Q^dagger`. It uses the full inverse and both endpoints
of every differentiated hopping; the average is constant in the stated
forest coordinates. The signed mass interval is retained. The factor
`g` for the scaled derivative is exact, and the complete complex
three-gradient costs at most `sqrt(3)` times the directional bound.

The two response derivatives and the covariance bridge form the five
edges of a connected network joining all four external roots. After
paying the rooted exponential weight, its five remaining position sums
are bounded by the stated geometric sum. The constant in equation (21)
includes all pairings and color-gradient directions:

\[
 3\cdot3\cdot13632=122688=18\cdot6816.

\]

The retained arguments are arbitrary complete unit spinor-color vectors.
Thus this is the full four-linear operator norm, summed over the other
three external positions with its connecting-tree weight. It is not a
selected spinor contraction. It is also not silently identified with
the larger canonical sum of all scalar Grassmann coefficients used by
C13; converting to that coefficient norm requires its explicit finite
coordinate factors and all other source degrees.

Every gauge, Haar, normalized kernel and fine-Pfaffian factor in the
GOOD law remains. The result is at each strictly positive coupling in
the stated domain, without a Gaussian limit. Physical retained-field
integration would change the gauge law by its retained Pfaffian, and
that later denominator is not controlled by this theorem.

## Acceptance boundary

The proved result is a full nonlinear GOOD covariance estimate,
uniform in finite volume, allowed cuts and positive cut interpolations,
and a complete retained quartic consequence in its stated rooted norm.
The rough compact complement and the declared curved coarse domain
must still be joined to it with their original normalized source law.
No C07 or C13 completion is assigned from this review alone.
