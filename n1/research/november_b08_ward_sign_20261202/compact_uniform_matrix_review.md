# Independent review of the uniform compact Ward matrix enclosure

2 December 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/rg_supplier`, distinct
from the root author of the uniform enclosure. This is an internal AI
mathematical and implementation review, not external human refereeing or
formal proof-kernel verification.

## Decision and exact review scope

The four reciprocal-period interval calculations certify, for the complete
compact ordered leading matrix at `m=-1/2`, every integer `N>=96` divisible
by three, and the original clock `t=N/3`,

\[
 \det\begin{pmatrix}
 \partial p_+/p_+&\partial Q_+/p_+\\
 \partial p_-/p_-&\partial Q_-/p_-
 \end{pmatrix}<-\frac7{16},
\]

\[
 \left\|\begin{pmatrix}
 \partial p_+/p_+&\partial Q_+/p_+\\
 \partial p_-/p_-&\partial Q_-/p_-
 \end{pmatrix}\right\|_{\rm F}^2<\frac{49}{16}.
\]

Both row norms are enclosed strictly above zero. The product of the two
singular values is the absolute determinant, and the larger singular
value is at most the Frobenius norm. Therefore the smaller singular
value is strictly greater than `(7/16)/(7/4)=1/4`.

This is a uniform analytic enclosure with a certified infinite-sum
remainder, not a sample of finitely many periods. The finite prefix
`N=36,39,...,93` and the extension of the original compact Laplace theorem
to a neighborhood of `-1/2` have separate author/review records and are
not claimed as independently replayed in this review. This certificate
does not estimate the actual finite-coupling Haar remainder at
`beta=4 log N` and earns no construction point by itself.

## Independently executed artifact and output

I copied and independently ran the root verifier snapshot with SHA-256
`280b100c47b6eda91ae09408b6eff3112c30893ed2405ad2998732370409b55e`.
Its arithmetic dependency was the unchanged prior exact thermal verifier,
SHA-256
`aa7d0f68856d91d7c51407b716727946ce3e4b900ff75499b359ed4612376f25`.
The copied snapshot and independent JSONL output are retained in this
reviewer's scratch directory. The output SHA-256 is
`fe06c3073d3ee96288852ab5f71a9e1401131b21fe23b1941425b34674cca03f`.

I executed `enclose(32, minimum, maximum)` for each of the following four
pairs, with Python integer and Fraction arithmetic and the imported
176-bit outward dyadic intervals. Execution exited with code zero.
I then independently checked the rational comparisons in the decision
above against every printed enclosure.

I subsequently inspected the final publication script
[verify_compact_uniform_matrix.py](verify_compact_uniform_matrix.py),
SHA-256
`dca7ea276f08dd8bd98568edde28ec2736cd7a45fbf8603c6fe8cfb0097ac8a4`,
and the final note
[compact_uniform_matrix_margin.md](compact_uniform_matrix_margin.md),
SHA-256
`00d09ba9fb19d79d0affddfd9bcd937841e7ccff5f507b5dcf83536c0c48ca1a`.
The final script changes the import to its published sibling and checks
that dependency's hash, makes the four intervals the default command,
and adds the exact positivity, determinant and Frobenius assertions
already checked independently above. No arithmetic function changed:
I inspected the full diff and verified equality of their abstract syntax
trees after removing assertions and the additional result-label field.
The final note's mode count, inequalities, reciprocal-period coverage,
tail fraction, table and physical scope match the independently executed
certificate. I did not repeat the unchanged four-piece arithmetic after
these publication-only and assertion additions.

| Period interval | Determinant upper endpoint, denominator `10^12` | Frobenius squared upper endpoint, denominator `10^12` |
|---|---:|---:|
| `[96,128]` | `-459815026167` | `3039666369581` |
| `[128,192]` | `-460767317986` | `2734538586095` |
| `[192,384]` | `-455660505375` | `2469263457347` |
| `[384,infinity)` | `-449220494249` | `2220629110577` |

The common scalar remainder for each row is exactly bounded by

\[
 \frac{1245406750845874976184579}
 {38685626227668133590597632000}.
\]

The code applies this as `[0,tail]` to each full norm and as
`[-63 tail,63 tail]` to each differentiated reading.

## Complete source dictionary

I fetched the new compact zero-mode source at immutable commit
`5d1780556db6877e8de47bc1bfd4e7d08b2d101c`,
[`fixed_period_compact_ward_sign.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d1780556db6877e8de47bc1bfd4e7d08b2d101c/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_period_compact_ward_sign.md),
Git blob `3685dcf6dc4a67142e2020a03e584e81d3da3310`.
Its complete compact leading electric zero reading is two thirds of the
old electric reading, and its magnetic zero reading is one third of the
opposite-spin electric reading. No mixed electric/magnetic harmonic
entry occurs.

At mass `-1/2`, after division by the common positive
`N^(-4) 2^(-N/3)` scale, the old forward and backward zero readings are
`6/(1+2^(-N))` and `6 2^(-N/3)/(1+2^(-N))`.
Their centered derivative multipliers are respectively `-3/4,+3/4`.
The verifier applies those multipliers before summing the electric and
spin-swapped magnetic terms. Its full norm uses both terms; its mixed
electric/full column uses the electric term alone. This matches the
source, including both harmonic arcs.

Nonzero spatial momenta use exactly the original four-leaf source
formula and all four fermion/photon orientation pairs. The centered
multiplier is exactly `-sinh(f E_f+g omega)`. The common positive scale
is removed from all three entries of both rows before taking their
ratios. No common factor is removed from only one summand.

## Reciprocal-period intervals and removable endpoint

The code parameter `q` is `1/N`. The four calculations cover
`[1/128,1/96]`, `[1/192,1/128]`, `[1/384,1/192]` and `[0,1/384]`.
Their union covers every required reciprocal period and includes the
limiting endpoint zero harmlessly.

For a fixed retained integer momentum coordinate `n`, the code encloses
`sin(pi n q)/q` by its endpoint values, with value `pi n` at zero.
This is valid because `sin(z)/z` decreases on the first quadrant.
The cosine-squared clover factor is separately enclosed by its endpoint
values. Keeping these quantities as separate intervals only widens the
result; no false independence is used.

Using the code's `total` and `cross`, respectively the sum of the three
squared scaled sines and the sum of their three pairwise products, direct
substitution into the pinned Wilson identity gives

\[
 \cosh E_{\rm f}-\frac54
 =q^2\frac{\text{total}+8q^2\text{cross}}
              {1+4q^2\text{total}}.
\]

The derivative of cosh between `log 2` and `E_f` lies between `3/4` and
`sinh E_f`. Consequently division by `3q` gives precisely the code's
lower and upper bounds for `(E_f-log 2)/(3q)`. The rewritten expression
has a factor q and extends continuously to zero; the implementation
never divides an interval by q.

The photon clock is `2 arsinh(q sqrt(total))/(3q)`. The inequalities
`z/sqrt(1+z^2) <= arsinh z <= z` give the two code endpoints, again with
the correct value at zero. Backward fermion weights are bounded by
`2^(-floor(minimum/3))` times the corresponding excess-energy exponential.
The floor only enlarges the upper bound when a subinterval endpoint is
not divisible by three. The fermion thermal divisor lies in
`[1,1+2^(-minimum)]`; the photon divisor retains its entire exponential.

The full-current weight is nonnegative by the previously reviewed
weighted-variance identity. Therefore replacing its interval lower
endpoint by its maximum with zero is valid. The unclamped upper endpoint
is retained. This is an enclosure of the original contribution, not an
observable alteration.

## All omitted-by-enumeration modes are included in the remainder

The finite cube has every centered momentum with `|n_i|<=32`, and
`2*32<96` ensures that none is a Nyquist coordinate on any admitted period.
Permutation and sign multiplicities therefore count that entire cube.
All other actual lattice momenta contribute to the analytic remainder.

For centered momentum `n`, write its Euclidean length as `r`, as in the
published tail argument. The existing estimate `w>=8r^2/N^2` and the
elementary identity `omega=2 arsinh sqrt(w/2)` apply. On `[0,sqrt 3]`,
`arsinh z/z` decreases. The exact rational series check in the new code
proves `sinh(3 sqrt(3)/4)<sqrt 3`, and hence `N omega>=3r`.
Its sinh remainder uses the first omitted term and the decreasing
successive-term ratio `((27/16)/(26*27))`; the direction is correct.

This strengthens the published nonzero-mode estimate to
`1160 r exp(-r)` in its common normalized units. On a shell of maximum
coordinate q there are at most `26q^2` centered lattice points and
`q<=r<2q`. The positive Taylor lower bound for exp(1) proves
`exp(-1)<3/8`. Thus the complete complement is bounded by

\[
 60320\sum_{q=33}^{\infty}q^3(3/8)^q.
\]

The script evaluates this exact rational sum by subtracting its finite
prefix from the closed geometric third-moment sum. Its derivative
multiplier bound 63 is the same valid full-Brillouin-zone bound from the
published theorem. Extending the finite torus complement to the infinite
integer-lattice remainder only enlarges the upper bound. In particular
this computation neither discards high momentum fields nor replaces the
complete observable by the finite cube.

## Outward exponential implementation

The new exponential enclosure first divides a nonnegative argument by
powers of two until the upper endpoint is at most `1/8`. Its Taylor sum
ends at odd index 31. The remaining alternating error is nonnegative and
bounded by the index-32 term. Interval evaluation of the polynomial plus
that upper error encloses the exact exponential. Repeated squaring then
restores the original argument. Intersection with `[0,1]` is valid for
the exponential of a nonpositive real argument.

The original dependency supplies outward floor/ceiling arithmetic,
integer square-root endpoints, the signed arctangent/sine remainders and
Machin's formula. No floating-point value enters an asserted comparison.

## Remaining physical obligation

The proved `1/4` matrix margin improves the sufficient comparison
tolerance. The separate mass-domain and current-positivity note supplies
strict positivity of both actual original row norms at `m=-1/2` and every
positive stiffness; that result is outside this review's own proof scope.
An actual original normalized matrix within operator distance strictly
less than `1/4` would therefore retain the negative determinant. The
present certificate supplies no bound on that finite-coupling distance.
In particular it does not prove
the desired sign at `beta=4 log N`, actual critical tuning, a full
renormalization group trajectory or a scoring change.
