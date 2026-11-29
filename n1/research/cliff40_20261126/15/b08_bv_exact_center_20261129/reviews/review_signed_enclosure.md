# Distinct internal AI review of the signed determinant section

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Author reviewed: `/root/signed_orientation_38`.
Input: PR 225, `478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`.
This is internal AI analytic review, not human refereeing or formal proof.

**Decision: accept the exact conditional enclosure calculation. No physical
center, mass bracket or completion increment is supplied.** Exact versions
are bound in `signed_section_review_bindings.json`.

## Independent reasoning

The hypothesis is the positive-semidefinite inequality between the outer
product of the two real normalized errors and their complete two-by-two
error matrix. Both quantities retain the same original `(Z_N c_2)^2`.
It is not enough to know only two diagonal error bars and posit an
off-diagonal entry.

At an actual numerator zero the first error is minus its supplied center.
Completing the determinant of the matrix difference yields equation (6)
of the reviewed proof. With a positive first diagonal this is precisely
the two-by-two positivity criterion. When that diagonal vanishes, the
off-diagonal must vanish and the remaining diagonal is the Gram determinant
divided by its positive original first entry. This verifies the boundary
case without an invalid division by zero. A zero original first Gram
entry forces its off-diagonal to vanish. The rank-one and zero-matrix
cases in the table follow directly. Thus the section and its
square-root-free exclusion are valid in all stated cases.

I separately derived the quotient interval using the support of the linear
functional with coefficients `(1,-mathfrak m)` on the same error ellipse.
The support radius squared is the full signed quadratic form, including
minus twice the off-diagonal times the ratio. Subtracting this from the
squared center gives the reviewed quadratic. The determinant-center
condition excludes zero everywhere on the ellipse, so the ratio is
continuous and its image is a compact interval. This justifies both its
endpoints and the singular cases; the ellipse being a permitted enclosure
does not assert that every boundary point is physically realized.

The independent replay uses a different factor matrix with Gram
`[[5,1],[1,10]]`. Intersecting its exact unit-circle parametrization
with a zero numerator gives determinant endpoints `-14/5` and `0`.
At the endpoint of the numerator range the remaining positive diagonal
is exactly `49/5`. An independently parametrized rank-one error family
has the singleton `7/2`. A separate support calculation gives the
ratio polynomial `6 mathfrak m^2-6 mathfrak m-4`; both exact roots are
realized by tangent unit vectors. These are auxiliary algebra data,
not physical Wilson readouts. The replay adds no primary scientific
groups or completion credit.

## Original-source and acceptance scope

The Wronskian and common-zero relations are imported, explicitly
attributed to their prior immutable source, and are not claimed as new.
The original electric-electric cancellation leaves a signed mixed
electric-magnetic response. Neither the inherited strict Gram nor a
positive local diagonal moment supplies its orientation.

The bracket implication correctly requires actual endpoint signs and
determinant exclusion throughout the possible-zero set between them.
A grid alone is not such an enclosure. The asymptotic implication
requires these data along the actual `beta_N=4 log N` trajectory; no
extra exact-root or simplicity condition is imposed on alternative
small-residual constructions. None of the examples meets those physical
hypotheses.

Commands independently run:

```sh
python -I -B reviews/verify_signed_section_independent.py
python -I -B signed/verify_ward_zero_section.py
```

The first replay is recorded in `signed_section_independent_replay.json`.
The second is compared with the author's frozen four-group receipt by
the packet gate. Both full thermal histories, the unfiltered probe,
original source response and normalization remain. The ledger and direct
Ward branch are unchanged. Accepted new completion credit: zero.
