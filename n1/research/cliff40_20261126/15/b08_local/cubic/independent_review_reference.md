# Independent review of the complete covariant cubic difference

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.
**Author reviewed:** ChatGPT, GPT-6 Astra Pro, coordinating `/root`.
**Human operator:** Li Botao. **Date:** 27 November 2026, Asia/Shanghai.

This is a separately attributed internal AI review. I did not author this
component or modify its proof, verifier, source registry or certificate. I
authored the companion compact-reference Gram component, which receives
its own distinct review from `/root/b08_connected_saturation`.

**Disposition: accepted without correction.** The all-link polynomial
identity and its exact unexpanded-row coefficient price are proved. No
interacting smallness, determinant margin, response estimate or B08
completion follows from this local identity alone. The original B08
remains open and the accepted Wilson score remains 40.

## 1. Original source and both endpoint orientations

I compared (1) with equations (18)--(19) of the pinned
`sources/current_and_ward.md`. The coefficient is precisely
\(g^2/4=1/\beta\), with the original canonical gluino normalization.
The mass term has zero link derivative. The two differentiated
Wilson hopping blocks in (2) retain their factors \(1/2\), their
relative signs and the antiperiodic seam signs.

The incoming derivative is correctly converted before the endpoint
blocks are combined. For every original adjoint transport, the full
Lie-algebra identity is

\[
\sum_b(\operatorname{Ad}U^{-1})^{ab}\operatorname{ad}(T_b)
=\operatorname{Ad}U\,\operatorname{ad}(T_a)
  \operatorname{Ad}U^{-1}.
\]

Consequently its action on the forward transport is
\(\operatorname{Ad}U\operatorname{ad}(T_a)\), and on the inverse
transport is
\(-\operatorname{ad}(T_a)\operatorname{Ad}U^{-1}\).
This gives exactly (3), including the placement of the generator.
It is a universal adjoint identity; its validity is not inferred
from the rational compact-link fixtures.

Using \(C^T=-C\),
\(\gamma_\mu^TC=-C\gamma_\mu\),
\(\operatorname{ad}(T_a)^T=-\operatorname{ad}(T_a)\), and
\((\operatorname{Ad}U)^T=\operatorname{Ad}U^{-1}\), I independently
reversed the second endpoint bilinear. Its Grassmann reversal gives
the first endpoint contribution with the same sign. Both factors
of two in (4) are therefore present. This is an equality of source
polynomials, requiring neither an equation of motion nor a fermion
inverse.

## 2. Exact subtraction and the two difference terms

The coincident cancellation (5) is correctly credited to the already
merged E07 inventory, including its separately attributed review.
It is not presented as new here. I checked its normalization against
the inventory's cubic row and exact replay description. As a distinct
algebraic check, I evaluated all 256 entries of the symmetrized
four-dimensional Clifford tensor contracted by the color-antisymmetric
three-gluino expression. Every entry vanishes exactly. This check
uses the full original Clifford matrices and is independent of the
author's exterior-word enumeration.

Expanding the two difference rows in (6) adds precisely
\(-2\gamma_\mu\lambda_x\) to the bracket of (4). Its complete
four-direction contraction is exactly the zero polynomial (5).
The author verifier separately records the nonzero single-direction
polynomials, so no directionwise cancellation is being assumed.

I reexpanded (7) and (8) coefficient by coefficient in the forward,
backward and central fields. The forward coefficient is
\(-(1-\gamma_\mu)\), the backward coefficient is
\(1+\gamma_\mu\), and the central coefficient is
\(-2\gamma_\mu\). Both the centered first difference and the
second-difference term are necessary. Neither term is replaced by
its smooth-field leading part.

The author verifier's 72 formal transport cases exhaust all
\(8\times3\times3\) coefficients because the endpoint expression
is linear in the eight transport matrices. Together with the full
coincident constant polynomial, these checks establish the complete
matrix-polynomial identity. They are stronger than sampling links.
The compact noncommuting fixture and its seam variants separately
test the interpretation in the original compact domain.

## 3. Coefficient price and complete field content

I checked the coefficient inventory without treating a difference
as two separately bounded values. The temporal contribution is
\(3\cdot2\cdot2\cdot4=48\); the three spatial directions
contribute \(3\cdot3\cdot2\cdot2\cdot8=288\).
Their sum is 336 per output, hence \(1344/\beta\) for all four
outputs. Exterior reordering of the complete independent
difference-row polynomial has 273 nonzero monomials per output
and exactly the same absolute coefficient sum. This is correctly
stated as an unexpanded-row price. It does not assign any physical
norm to an arbitrary-link covariant difference.

The full ambient source algebra has nine sites and 108 Majorana
coordinates. The fixture has nonzero coefficients involving 96
coordinates. The other twelve are exactly the original temporal
Wilson hopping zeros; they are not deleted integration variables.
All four output spinors, all three colors and all nine sites remain.
The fixture's 455 monomials per output and 728 repeated-color
monomials across the four outputs confirm that the identity-link
color argument cannot be carried to arbitrary transports merely
by counting source parity.

At identity links each difference row preserves its color. The
scalar local mass action is color diagonal, so each internal
contraction in a cubic monomial vanishes, also under local mass
insertions. Each six-field square therefore retains the unique
color-matching three-line crossing pairing. The statement that
the two differences can lie on the same covariance line or on
different lines is necessary and is explicitly retained. This
identity-source observation is not a claim about the full compact
weak-coupling current reference or the interacting measure.

## 4. Integration, responses and B08 scope

An exact source-polynomial identity survives complete fine-field
integration and exact blocking. This does not identify one
coarse coefficient with the complete blocked source or remove
the generated higher Grassmann degrees. Section 4 states this
correctly.

The source is explicitly mass independent and proportional to
\(1/\beta\) at fixed links and fields. Derivatives of physical
expectations also differentiate the full measure. Link derivatives
of the transports can create undifferenced neighboring fields.
These limitations are explicit and prevent the difference identity
from being mistaken for a uniform coupling-response estimate.

No physical spectral gap, infinite-volume clustering or
Yang--Mills mass-gap theorem is used. The full interacting
source-factor comparison, endpoint signs and trajectory-domain
control required by the original B08 remain separate tasks.

## 5. Read-only replay and frozen provenance

I ran

```text
python3 -I -B b08-local-20261127/cubic/verify_covariant_cubic_difference.py --check
```

The result was **PASS, 17,259 exact checks**, matching the frozen
certificate without regeneration. The additional 256 Clifford
tensor checks described above are separately attributed review
checks; they are not included in that author-verifier total.

The read-only replay verifies all four source records' byte counts,
SHA-256 digests and Git blob identifiers. I read the relevant
normalization and cubic statements in the original Ward source,
the physical adjoint source, the prior identity-cubic source bound
and the merged E07 inventory. The first three records are pinned
to scientific parent `e73b5f462ca661f3fee0d7b365915e79d7c921d9`;
the E07 inventory is pinned to inspected main
`d752d60d42443378ada25f04e6d5d80e5b13b9bc`.

The companion `independent_review_receipt_reference.json` fixes
the exact reviewed bytes, including all imported source files.
No proof-assistant certification or independent human review is
claimed.
