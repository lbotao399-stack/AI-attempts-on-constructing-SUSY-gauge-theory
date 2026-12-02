# Distinct review of the actual fixed-cutoff negative compact Ward sign

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/mass_bracket`, distinct
from the compact-sign author `/root/actual_sign`. This is an internal AI
review, not external human refereeing or proof-kernel verification.

## Decision

Accept the [compact-sign theorem](compact_negative_thermal.md) at its
stated scope: for every fixed admitted period there exists a finite
stiffness threshold above which the **original compact signed Ward
numerator** at mass `-1/2` is strictly negative. The theorem retains
all compact holonomies and both histories. Its threshold is not bounded
by `4 log N`, and it does not complete B08.3.3 or earn a score increment.

The final proof SHA-256 is
`ec0c0039bd0e3fbf898e9deb2a6d14f9a11a39d2e866940a50d2375512ce754d`.
Exact artifact bindings and the finite replay record are in the
[review receipt](compact_negative_thermal_review_receipt.json).

## Source and mass-domain checks

I independently fetched and read the original compact Ward theorem at
`43e9be571916c970549ea327bff3f362dd98b2b1`, its detailed logarithmic
Laplace expansion at `b3b30aa366f6eab57bb95daf1226164fc4b7686f`, and
the complete compact spatial-zero dictionary at
`5d1780556db6877e8de47bc1bfd4e7d08b2d101c`.

The electric spatial-zero term is two thirds of the former Maxwell
electric term. The magnetic spatial-zero term is one third of the
opposite-spin electric term. The full norm contains both; the mixed
electric/full reading contains only the electric term. Applying the
original derivative multipliers before combining these terms gives
the four signs and coefficients in the author's equation (5).
Direct substitution gives the complete two-history identity

\[
P=4(A_B L_E+A_E L_B).
\]

The nonzero spatial modes are unchanged. The inherited six axial-mode
lower contributions and the upper bound on the entire potentially
positive remainder therefore continue to prove the displayed negative
raw leading margin at every `N>=96` divisible by three. The new zero
contributions all have the favorable sign. They were not used to omit
the remaining modes or the cross products in the determinant.

The extension of the original compact theorem outside its originally
stated small mass cap is proved explicitly in
[compact_mass_domain_and_current_positivity.md](compact_mass_domain_and_current_positivity.md).
I checked the source hypotheses directly: the full flat Wilson
matrix has squared singular gap at least `1/16` for every commuting
holonomy on `[-3/4,-1/4]`; the central Pfaffian stays positive; the
gauge geometry is mass-independent; and all complete Berezin
polynomials and their mass derivatives remain smooth. The original
normal and central cone integrals consequently apply on that interval
at each fixed cutoff. No uniform-in-cutoff remainder was inferred.

That companion note also extends the pinned complete-current
faithfulness proof to every finite `m>-1`, `beta>0`, proving actual
`p_+>0` and `p_->0` at the proposed endpoint for every positive
stiffness. I authored that domain-extension argument; `actual_sign`
independently reviewed it against the exact original source. My
review of the compact-sign theorem does not relabel this domain
extension as a self-independent review.

## Independently executed exact finite prefix

I independently ran the complete finite calculation:

```sh
python -I -B actual-sign-next/verify_compact_negative_thermal.py --source-dir negative-endpoint-work
```

It exited with code zero for all twenty periods `36,39,...,93`, using
only the frozen rational arithmetic dependency. The executed wrapper
SHA-256 was
`cc997633a0ad5d3c3fb56f90423ea40e2f5400f2578a2f4ec58523fb80f36b91`.
Its raw outward enclosures were printed in the execution record.

The final wrapper has only two changes: its Frobenius-squared assertion
is strengthened from nine to four, and its reported singular-value
bound from `1/6` to `1/4`. Reversing exactly those two string changes
reproduces the executed wrapper's hash. I independently checked every
new assertion against the already executed exact enclosures and
verified that all twenty raw determinant and Frobenius upper endpoints
match the final author receipt. The final wrapper itself was not
replayed again by me.

The largest upper endpoint of the squared Frobenius norm was

\[
\frac{3821047009906}{10^{12}}<4,
\]

and the largest determinant upper endpoint was

\[
-\frac{701377083256}{10^{12}}<-\frac12.
\]

All row norms were strictly positive and every normalized Ward
denominator was greater than `3/4`. Thus each prefix matrix has
smaller singular value strictly greater than `(1/2)/2=1/4`.
The same verification retains the original all-mode sums and all
thermal orientations; no floating-point value decides a bound.

## Uniform margin and actual-sign transfer

The stronger `N>=96` result comes from the separately authored
[uniform matrix certificate](compact_uniform_matrix_margin.md).
I read its analytic construction and the independent review by
`rg_supplier`: the four reciprocal-period intervals cover the entire
required infinite tail, and the explicit infinite-sum remainder
retains the complete mode complement. Its interval outputs satisfy

\[
\det< -\frac7{16},\qquad
\|\text{normalized matrix}\|_{\mathrm F}^2<\frac{49}{16},
\]

giving smaller singular value greater than `1/4`. The four-piece
computation was independently executed by `rg_supplier`, not by me.
Its distinct final review and exact binding are recorded separately.

The actual normalized matrix converges to the compact matrix at
each fixed cutoff, with positive original row norms. The positive
signed partition and the exact original two-history determinant
identity therefore transfer the strict sign for every sufficiently
large stiffness at that fixed cutoff. An actual operator-norm error
less than `1/4` is sufficient, because the straight segment remains
invertible and its real determinant preserves sign.

The complete noncentral finite-part term and the remainder in the
compact Laplace source are controlled only at fixed cutoff. Their
relative control at the simultaneous stiffness `4 log N` remains
unproved. Actual critical-cap tuning, a compatible all-depth
trajectory, and the score remain unchanged.
