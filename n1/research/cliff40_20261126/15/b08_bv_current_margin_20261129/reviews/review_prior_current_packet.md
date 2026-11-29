# Internal AI analytic review of the inherited current-margin packet

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
Human operator: Li Botao. This is a separately attributed internal AI
review of the earlier authors' files. It is not external human
refereeing or formal verification. It does not self-review the new
`full_degree_staple_obstruction.md`, which has separate reviewers.

Input scientific revision: PR #229,
`de25a119e610177b1b97456b57e6f7380c62cc61`.
The reviewed continuation files were unpublished local files. Their
exact reviewed bytes are bound below; their existence is not treated
as a published commit.

## Reviewed bytes

Paths in this table are relative to the continuation packet root.

| File | SHA256 |
| --- | --- |
| `current/old_current_margin_obstruction.md` | `90b6567b69f64e5dfcf51ef9a317ddb1191297ff8199a293d86db5c95095a68b` |
| `source/complete_current_center_blocks.md` | `050ad60a697239454d82469d7d4ebe1313271a9fd274008aa079fffce5db95e9` |
| `tail/contracted_gauge_remainder.md` | `5f6f96f8a5bda08720ac580f086fe72b44e7307eb056f5f773ddf7b9cab82f9b` |
| `current/verify_old_current_margin.py` | `b97d0f580c1667529696ca398d5e294d2d2ba2a5acaf48032fb3c836c9c7ccca` |
| `source/verify_complete_current_blocks.py` | `eb202f8134d1cb851ce4e0c89cd5296ef7d34be38b684b08dcd33686ae742137` |

## 1. Original scalar-budget obstruction

The selected temporal links are those with spatial-coordinate sum
zero modulo three. A temporal plaquette has two temporal edges at
adjacent spatial sites, so at most one is selected. Exactly `N^4/3`
links are selected, each has six incident plaquettes, and the batches
share no plaquette. This proves the conditional product structure
without assuming independence of the remaining gauge links.

The normalized Haar integral of the square of one complete star is
`exp(-12 beta_N) 2 I_1(2|v|)/(2|v|)`. The positive radial series and
`|v|<=6 beta_N` give the displayed norm bound. The finite six-factor
kernel differs from it by at most `6q`. Cauchy--Schwarz against the
**actual complete** Haar source second moment then gives equation (11)
of the reviewed obstruction. The upper bound is valid even when the
source coefficients couple every selected link.

The reviewed inequalities (12)--(16) have the correct directions:
the radial norm is less than `1/32`, the six-tail correction is less
than `1/32`, and the coefficient of the first omitted Bessel function
gives the strict lower tail bound `q>N^-276`. In the latter step,
`n=ceil(16 beta_N)<=17 beta_N`, `n!<=n^n`, and `log 34<4` suffice.
The comparison `16^(-N^4/3)<N^-276` follows from the stated elementary
logarithm bounds. Therefore the old scalar-tail current margin is
strictly negative at every original mass and period.

This does not contradict positivity of the physical current: a
negative certified lower budget can coexist with a positive quantity.
The paper does not infer a physical sign or nonexistence from it.

The source-degree argument in reviewed Section 5 also checks out.
The complete degree-thirteen matrix-coefficient space has dimension
`sum_{n=1}^{14}n^2=1015`; its complete evaluation functional gives
the stated norm bound. That argument proves the grouped-budget
obstruction when `beta_N>=1024`, as stated. The new companion theorem
strengthens its domain but is not needed for the validity of this
reviewed older claim.

## 2. Original clover block decomposition

The four original clover anchors are `x`, `x-mu`, `x-mu-nu`, and
`x-nu`, with the ordered holonomies and transports retained. At the
time-slice sink, a spatial geometric plaquette has four descriptions,
whereas a temporal plaquette has two descriptions in each of the
two adjacent temporal slabs. This gives exactly `24N^3` sink leaf
descriptions, `9N^3` geometric sink blocks, `576N^3` probe-sink leaf
terms, and `216N^3` complete geometric blocks.

All vacuum and complementary Pfaffians involve only adjoint links
and are unchanged by each individual link-center sign. Each original
clover curvature leaf carries its geometric plaquette boundary.
The separated probe and sink supports are disjoint throughout the
original domain. Two distinct probe-sink geometric pairs therefore
have distinct center characters: equality on the probe support
forces the probe plaquette to agree, and equality on the sink support
forces the sink plaquette to agree. Haar integration eliminates only
unmatched complete cross terms. It leaves every coherent same-block
corner cross term and all Pfaffian coefficients.

Consequently the actual second moment decomposes as in equation (5),
with `1728N^3` surviving ordered leaf pairs. The common-sector counts
in table (9) are correct: the two middle temporal slabs give
`576N^3` in the `c,tau` and `c,s` cases; all four slabs give
`1152N^3` in the `tau,tau` and `tau,s` cases; the additional spatial
blocks give `3456N^3` in the `s,s` case. These counts are geometric
counts, not global tensor-operation counts.

The finite sum over link-center signs in equations (12)--(17) is an
exact change-of-variables identity for the complete source. Every
source block and all its signs remain in the result. The squared-error
formula retains all four terms. Its auxiliary same-history norm is
not substituted for either of the two independent physical histories.

The mass insertion is center invariant. A link derivative commutes
with a central sign change; a plaquette force changes the boundary
label by exactly its plaquette boundary. These facts justify the
contact inventory in equations (20)--(26), including the normalization
derivatives. The reviewed note correctly refrains from assuming that
the full breaking source has only the unvaried current's blocks.

## 3. Grouped scalar remainder and signed source-weighted remainder

The six-factor telescoping estimate retains five mixed kernels when
one factor is replaced by its remainder. The resulting
`6q(a_5+5q)` star error has the correct conditional norm. Splitting
the remaining plaquette product from the complete stars yields
equation (8), including its first nonnegative term. Its difference
of powers is represented by a positive finite geometric sum, so
the analysis does not rely on subtracting rounded extensive powers.

The relative-weight estimate retains `exp(-2 beta_N)=N^-8` as the
actual plaquette minimum. It proves positivity of the finite kernel
at this cutoff and relative control of the positive gauge weights.
The reviewed note correctly does not transfer that positivity to a
signed Pfaffian-source integral.

The source-weighted three-term square uses staple arguments `2v`,
`v`, and zero. Differentiation is in an independent formal argument
before its substitution, so no spurious powers of two appear.
All terms of the complete source polynomial are retained. The
middle signed contribution is subtracted after contraction.
The weighted paired Gram must use all twenty-one real bilinears
per weight; the eight unweighted identities cannot remove weighted
families. The explicit family counts `39` and `63` have this scope
and are not a complexity theorem.

## Executed checks and decision

Commands actually run, read only, from the reviewed directory:

```text
python3 -I -B current/verify_old_current_margin.py
python3 -I -B source/verify_complete_current_blocks.py
```

Both passed: the first reported four exact mathematical groups and
three pinned source files; the second reported seven exact groups.
These are repeated replays of the earlier authors' checks and earn
no additional independent scientific groups. The analytic review
above is separately attributed; it is not inferred from the replay.

**Decision:** the three mathematical notes are sound at their stated
scope. They evaluate no complete physical gauge center or actual
source second moment, establish no admissible numerator bracket or
same-mass determinant margin, and construct no admissible small-ratio
family. They do not complete any acceptance leaf. Keep the ledger,
criteria, weights, and direct Ward line unchanged; reviewed score
remains `1011/25=40.44`.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
