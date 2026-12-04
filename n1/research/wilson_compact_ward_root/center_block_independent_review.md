# Independent review of complete Wilson center-block conditioning

Human operator: Li Botao. Reviewer: OpenAI ChatGPT GPT-6 Astra Pro,
`/root/acceptance_audit`. Date: 5 December 2026, Asia/Shanghai.
This is a distinct internal AI mathematical review and separate execution,
not external human refereeing or formal kernel verification.

## Decision and bound files

**Accepted at the stated exact conditional-expectation and variance scope.**
The construction preserves the complete original signed Ward readings,
integrates an extensive independent center block, and gives the claimed
matrix covariance and two-history variance comparisons. It does not
determine the remaining signed mean or complete B08.3.3.

| Reviewed artifact | SHA-256 |
|---|---|
| `center_block_conditioning.md` | `8ce0842ec4a0d6c6c2d5e203ac26c04b2728ed718b88becc35619d48c72adf95` |
| `verify_center_block_conditioning.py` | `754788622713094d6da281d624361771e1f4569ee01b53309478e804975933fe` |
| `center_block_sources.json` | `103357ba8ed02d266a216ae0d4e3bf97f167e616ac91999a0cc6b4a967f990e9` |
| `center_block_conditioning_receipt.json` | `d730a1dd87dca0fb56f5fa95429a261b477b0e14eadbb48b6044bb0ed4785572` |

The independent execution receipt has exactly the same bytes as the author
receipt. The commands and the limited numerical scope are recorded below.

## Original measure, geometry and full source identity

The active set fixes one direction and one transverse coordinate sum
modulo three. Because the original periods are divisible by three, this
coloring agrees across all periodic seams, including odd periods. The two
parallel links in a plaquette have different colors. A block therefore
contains at most one edge of each plaquette, and its cardinality is exactly
`N^4/3`. Four directions and three colors give twelve blocks.

Disintegrating Haar measure over the double cover from SU(2) to its adjoint
group gives equally weighted center lifts before insertion of the action.
Every active center sign occurs linearly in six plaquette half-traces.
The no-shared-plaquette property eliminates interactions between the active
signs. Their conditional law is therefore exactly the product in (2),
with the full six-staple sum and the original Wilson stiffness. Negative
staple sums are allowed; no positive-representative condition is used.

An arbitrary center flip preserves every adjoint link matrix. Consequently
it preserves the entire original Wilson operator, seam, oriented Pfaffian
and every complementary Pfaffian minor at every mass, including physical
zero modes. The full original cofactor can be taken outside this finite
conditional integration. Its sign has not been discarded.

I checked the source clover definition and all four oriented words against
`current_and_ward.md`, equation(4). A clover leaf is linear in its one active
sign, if present. At `t=N/3`, the source and the union of the three sink
clocks have disjoint link supports with the stated minimum separation.
No active sign therefore appears twice in a source/sink product. The
conditional product of clovers is the product of their conditional
expectations. The same identity survives every original sum, spin
projection and centered difference by linearity. Singular physical Wilson
matrices are covered by the undivided-minor formulation.

The conditional identity applies to the pure Wilson probability with the
complete cofactor inside the mark. It is not a change to the signed
physical measure. Returning to raw integrals or using the same physical
denominator multiplies both sides of each variance comparison by the same
positive squared normalization. The caveat about a center-dependent
importance proposal is necessary and is present.
The raw cofactor identities hold at every real mass. A statement divided
by the physical partition function presupposes that this original
denominator is nonzero; no normalized identity at a partition zero is
asserted.

## Covariance calculation and quantitative gain

With the conditioned data fixed, each row is exactly a polynomial of
degree at most two in the independent center signs. Expanding around their
actual conditional means produces (5)--(6). Distinct centered singleton
and pair monomials are orthogonal. Their norms are respectively
`sech^2(beta B_e)` and the product of the two such factors. This proves the
full six-by-six covariance identity (7), including every cross covariance.

At the actual running stiffness, `|B_e|<=6` gives the lower bound in (8).
The inequality `4N^48/(N^48+1)^2 >= N^-48` follows from
`2N^48 >= N^48+1`. In (9), expressing each original linear coefficient
through its centered coefficient and applying Cauchy--Schwarz costs at
most `4(d-1)` times the pair-coefficient square after summing over the
linear index. Adding the original pair square gives the sharper possible
factor `4d-3`; the displayed `4d+1` is conservative and valid. Combining
this with the squared variance floor gives (10) with the declared
`d<=N^4/3`.

This is a lower bound on the conditional noise removed, relative to the
same fixed-field uniform-center noise. It is not a signed mean bound,
a relative sign margin, or an upper bound on the variance left after
conditioning. These exclusions are correctly stated.

For two independent histories, expanding
`tr(J (bar Q+D) J (bar Q+D))-tr(J bar Q J bar Q)` yields
`2 tr(J D J bar Q)+tr(J D J D)` when `J` is symmetric. Both terms are
nonnegative squared matrix norms even when `J` is indefinite. The complete
nonsymmetric expression in the revised proof has the required transpose
in each term. The signed means agree, so this is also the variance
difference. No strict reduction is claimed in every direction.

Uniform random selection of one of the twelve blocks, independently of the
field, averages these comparisons and preserves every mean. Twelve
successive uses of the simple clover substitution would be a different
operation because the first conditioning changes the remaining
observable. The proof explicitly excludes that inference.

## Generated-group extension and original Haar-null control

I separately reviewed Section5 and the original all-origin mask proof.
At each fixed mask background the active-link action is
`E_g+sum_e B_e^(g)-sum_e epsilon_e B_e^(g)`. Summing the active signs gives
the weight
`exp[-beta(E_g+sum_e B_e^(g))] product_e 2 cosh(beta B_e^(g))`.
The extra exponential containing the staple sum is essential and is
retained. The conditional row uses this weight for both its numerator and
denominator. Evaluating only the original mask weights would be incorrect.

The original mask group and the independent block-sign group commute.
Every element of their generated group has exactly the cardinality of
their intersection as its number of presentations in the double sum.
This multiplicity is constant, independent of the field, and cancels in
the normalized quotient. It does not require the intersection to be
trivial.

At zero stiffness the weights are equal. For every fixed block lift the
inherited four-mask or sixteen-mask sum cancels each complete original
row at every origin. Summing these zeros over all block lifts therefore
preserves the existing exact Haar-null identity. This conclusion imports
the correctly identified all-origin mask proof; the new local generated-
group fixture is not described as a new proof of that mask theorem.

The sigma-algebra invariant under the generated group is contained in
both subgroup-invariant sigma-algebras. Thus its conditional mean is the
conditional mean of either subgroup mean. Conditional Jensen gives the
matrix second-moment reduction for rows. For two independently sampled
histories, their product sigma-algebras have the same inclusion; the
conditional expectation of the bilinear contrast is the product of the
two corresponding conditional rows. Jensen then gives the asserted
second-moment dominance over either subgroup conditioning. This argument
does not require the two weighted subgroup averaging operators to commute.

Finally, the generated-group conditional law is the correctly normalized
mixture of its block conditional laws. Its covariance equals the weighted
mean of their covariances plus the covariance of their means. This proves
the final positive-semidefinite gain statement, including when the group
presentations repeat with the constant intersection multiplicity.

## Source verification

I independently fetched the seven immutable source objects in the manifest.
Their Git blobs match the listed values, and I independently rehashed all
seven local caches against both their Git-blob and SHA-256 digests. The
current-and-Ward clover convention and the full original sampling rows
agree with the proof. The November QCD declaration
`Calibration.Transported` at the pinned source multiplies the initial
density by the physical mark; no donor massless or RG theorem is assumed
in this conditional-center calculation.

Current main instructions and the canonical score were checked at
`496b64b7c802cf87e13431a8b22630ea45a352a2`. The scientific input is PR298
`700f96551bdab198120074e2c5b9bb5bc847adf2`. Live Issue15 is open and retains
Li Botao as owner. No ownership or remote scoring object was changed.

## Actual replay and its limits

The reviewer executed the complete script separately:

```sh
python3 -I -B verify_center_block_conditioning.py --output center_block_independent_replay.json
```

The independent output matches the author's receipt byte for byte.
The program uses integers and rational arithmetic. The substantive
checks include:

- all twelve residue-block patterns and periodic seam representatives;
- the full `972 x 972` Wilson matrix at period three, expressed in its
  independent identity/gamma coefficient basis, at masses `-1/2592`
  and `-1/2`, with center-flipped links;
- 2,916 complete source/sink curvature tensor components on three actual
  binary-tetrahedral link fields at periods `36,39,42`, after summing the
  sixteen lifts of a four-link subset of an independent block;
- another 2,916 tensor components for the generated-group formula,
  including its cosh normalizer, checked by direct enumeration of thirty-two
  lifts after adding one actual center generator;
- exact running-coupling weights, full covariance entries, degree-two
  coefficients, variance floors and twelve two-history contrast tests.

The complete tensor calculation retains all four leaves and all three
sink clocks. Its six selected nonconstant tensor components are explicit
diagnostic variables for the universal covariance algebra. They are not
the six physical gauge-integrated Ward readings. No physical cofactor is
numerically inverted at period36, and no unrestricted Haar integral is
evaluated. The entire extensive block is covered by the analytic
conditional-independence argument, not by an exponential enumeration in
the finite replay. The quadratic-form diagnostics are finite tests; the
matrix inequalities for every direction are proved analytically above.

## Acceptance boundary

The original source family and signed normalization are retained. The
remaining first moment, production of independent equilibrium draws,
cofactor cost, actual signed margin and required all-cutoff coverage are
still open. No finite orbit or matrix identity in this packet supplies
`P_N<0`. The reviewed Wilson score remains `1012/25=40.48`, and no
B08.3.3, mass trajectory, physical-source or induction credit is awarded.
