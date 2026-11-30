# Independent review of the complete electric center contractions

30 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Author reviewed: `/root/staple_tensor_extension`.
Input: PR #231, `a00e789ab1062eeca85dc33fa8f1c42cccb71fce`.

**Decision:** accept the complete selected-sign contraction identities,
the exact Schur lower term, the conditional aligned-star obstruction
at all admitted periods and masses, and the finite interval at the
unchanged period and cutoff. No physical electric center, global
certificate failure, numerator endpoint, determinant margin or tuned
family is established. New completion credit is zero.

## Complete sources and tensor contractions

The selected temporal links have spatial coordinate sum zero modulo
three. No plaquette contains two selected links. Their number is
`N^4/3`. The centered electric sink marks selected links on precisely
four time slabs, with `4N^3/3` possible edge labels; the full point
probe marks exactly two additional temporal links. The adjoint Wilson
matrix and its complete complementary Pfaffians are unchanged under
each selected center sign.

The leaf grouping therefore retains the entire physical source in
`4N^3+3` possible groups, including the empty edge labels. Both
centered-difference coefficients, all source planes and every clover
leaf stay in those coefficients. The coefficients are not independent
surrogate variables. Their dependence on all original gauge variables
and the full fermion polynomial remains.

I checked the exact product formula for all three weights `w^2`,
`w w_J`, and `w_J^2`. A source-group pair contributes the full even
or odd binary moment of each selected link according to the symmetric
difference of its edge labels. The weighted odd factors need not
vanish. The tensor product of the complete sink and probe matrices
keeps every off-diagonal source product.

At period 36 the counts are:

| Quantity | Exact count |
|---|---:|
| Selected temporal links | 559872 |
| Selected sink edges | 62208 |
| Selected probe edges | 2 |
| Source-invariant selected signs | 497662 |
| Original sink leaves | 1119744 |
| Original probe leaves | 24 |
| Complete leaf-pair slots | 26873856 |
| Possible grouped source coefficients | 186627 |
| Ordered group products | 34829637129 |

The program enumerates all leaves and verifies the factored mapping
of every leaf pair. It neither materializes all group products nor
assigns numerical values to the original Pfaffian coefficients.

## Exact lower term and its limits

The source column is independent of the 497662 vacuum signs. Thus
averaging the full squared remainder over these signs gives a scalar
quadratic form in the two marked weights multiplying the entire source
outer product. Completing that square leaves exactly

```text
<w_J,vac^2> - <w_vac w_J,vac>^2 / <w_vac^2>.
```

The first square reproduces the complete negative mixed term with
coefficient `-2`. The remaining coefficient is nonnegative. Cauchy's
inequality on the marked signs gives the finite-center outer-product
bound with denominator `<w_J,vac>^2`; this denominator is strictly
positive by the imported pointwise positivity theorem. Consequently a
coefficient at least one makes the conditional error matrix minus the
conditional finite-center outer product positive semidefinite. This
prevents the three prescribed principal-minor exclusion tests on that
conditional matrix, including a zero conditional center.

This statement concerns the particular matrix formed by squaring the
unaveraged complete remainder. It does not lower-bound the magnitude
of the actual signed integration error, and it does not rule out a
smaller valid error matrix formed by additional exact integration
before taking the square.

## Uniform analytic bound and exact finite interval

For the compatible aligned stars, the exact full values are `1` and
`N^-48`; the finite values are `k_J(1)^6` and `k_J(-1)^6`. The
two-sign determinant is the square of their cross difference.

The inserted explicit ratio bound for omitted Bessel coefficients
justifies the alternating-tail comparison `225q/256 < |tail| <= q`.
I separately checked both cutoff parities. Factoring the difference
of sixth powers gives the stated strict cross difference exceeding
`N^-316/32`; dividing its square by a denominator below four gives
the overlap defect exceeding `2^-12 N^-632`. The squared finite norm
to squared finite mean exceeds `130/81 > 3/2`.

There are more than `N^4/4` vacuum signs. The logarithm of the resulting
lower coefficient exceeds

```text
N^4/12 - 632N - 12 >= (3888-632)N - 12 = 3256N - 12 > 0.
```

This proves the claimed conditional bound for every admitted period,
without any change of cutoff or mass window. Continuity gives an open
neighborhood of the compatible aligned data. It does not give a uniform
bound over the remaining continuous gauge variables.

At period 36, the complete retained-character calculation and root's
independent omitted-tail calculation both give the overlap defect in
`(2^-2073,2^-2072)`. The first scalar factor after exponentiation lies
in `(2^497661,2^497662)`, and the second factor lies between half of
497662 times the defect and 497662 times the defect. Hence their
product is strictly in `(2^495605,2^495609)`.

The root verifier imports no author arithmetic. I read and replayed
its exact rational calculation: logarithmic enclosures, six omitted
Bessel orders 230 through 235, positive and alternating remainder
bounds, and the final integer exponent inequalities. It is a distinct
arithmetic confirmation, not a separate primary result.

## Pairing, compatibility and normalization

The full spatial-slice involution affects only the four marked sink
slabs. Every vacuum star is unchanged. Thus replacing both marked
weights by their odd parts preserves the same vacuum Schur coefficient;
the proof correctly extends to that smaller odd-source matrix.

The balanced three-plus/three-minus staple assignment is globally
compatible. Each constrained spatial edge meets at most one selected
site; one marked time slab can repair each temporal product. The
constructed spatial-link signs are periodic, including for odd periods.
Both vacuum weights are constant on their center orbit, so the Schur
coefficient is exactly zero. This disproves uniformity of the aligned
coefficient; it is not a physical-current zero or a negative physical
result.

Both electric character boundaries and all original contacts remain.
No small source-support statement is transferred to an undeclared
gauge-force source. The common auxiliary gauge field in the nine
products does not identify the independent physical histories in the
numerator or determinant. All normalized statements retain the actual
current and the inherited joint divisor `(Z_N c_2)^4`.

## Frozen replay

The frozen author verifier passed in read-only mode: three primary
method groups; eight immutable repository input checks; all 26873856
source leaf-pair slots accounted for; the exact finite coefficient
interval reproduced. Four rational identities are internal checks in
one algebra group. The independently authored omitted-tail program
also passed its frozen receipt comparison. Neither program evaluates
the original signed electric center or the remaining continuous gauge
integral.

The adjacent JSON binds the four author-component files, the eight
immutable dependencies and root's two arithmetic review files. This
review adds zero primary groups. The reviewer authored the separate
endpoint-reflection calculation; root supplies that calculation's
independent review.
