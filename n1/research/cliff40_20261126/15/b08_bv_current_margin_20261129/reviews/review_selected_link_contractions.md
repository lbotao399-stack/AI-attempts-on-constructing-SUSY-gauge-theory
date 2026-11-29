# Independent internal AI review: complete selected-link contractions

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
Human operator: Li Botao. Author under review:
`/root/staple_tensor_extension`. This is internal AI review, not
external human refereeing or a formal proof-system certificate.

Scientific input is PR #229 at
`de25a119e610177b1b97456b57e6f7380c62cc61`.

## Exact reviewed files

| File | SHA256 |
| --- | --- |
| `complete_selected_link_contractions.md` | `033293a877492a16832de3387038993caa776f775f2d640577b596faf4771b0b` |
| `verify_complete_selected_link_contractions.py` | `f67fbba10edb825cdfba39945959ab8f73d17622a8560fb2933684a59bbdd930` |
| `complete_selected_link_contractions_receipt.json` | `4f2b3f382f4785c4d2f895b50d2a86471e4f2c337ab620b383cc59d2eb683f9e` |

## Analytic checks

**Original geometry.** A selected temporal edge has spatial-coordinate
sum zero modulo three. Each temporal plaquette contains at most one
selected edge. In the original probe clover, the selected edge can
only lie at spatial origin at time `0` or `N-1`. The `c_i` sinks
give selected edges in slabs `t-1,t`; the full `s_i,tau_i` family
extends this to `t-2,t-1,t,t+1`. Each slab has `N^3/3` selected
edges. A source contains two original curvature leaves, one at each
separated support, so its odd selected-edge pattern contains zero or
one edge from each support. The upper counts `2N^3+3` and `4N^3+3`
follow. Adjoint Pfaffians and transports supply no extra odd edge.
The grouping preserves every original coherent corner and spinor
coefficient. Distinct groups are Haar orthogonal.

**Exact star norms and scalar error.** Center averaging of each
complete even or odd group gives exactly the cosh and sinh factors.
Their squared norms are `exp(-12 beta_N)[F(2v)+1]/2` and
`exp(-12 beta_N)[F(2v)-1]/2`. Both are bounded by the displayed common
scale. The six-plaquette telescoping error retains the other five
mixed factors, so `6q(a_5+5q)` is valid. Center averaging cannot
increase that norm. The common scale is at least `a_6/2`; therefore
the relative star error is less than `18q`.

The remaining-factor error is at most `4N^4 q`. The star-product
error is at most `36S q` by the elementary nonnegative binomial
bound and `18S q<1/2`. Their sum is exactly `16N^4 q`.
Cauchy--Schwarz across all complete orthogonal source groups gives
equation (10), using the actual full Haar second moment. No
factorization of its Pfaffian coefficients is assumed.

**Two independent histories and matrix normalization.** A complete
linear combination of the numerator and determinant kernels has at
most `(4N^3+3)^2` selected-edge sign patterns. Each history has its
own `S` selected links and `4N^4` remaining plaquettes. Thus its
conditional error norm is bounded by `32N^4 q` times the common
star scale to power `2S`. Squaring gives the coefficient and exponent
in equation (12), with precisely one factor `(4N^3+3)^2`.
Applying the scalar estimate to every real linear combination proves
the symmetric-matrix order statement. Pairing the two history orders
is allowed by symmetry of the same product weight. It retains
independent histories and the complete paired Haar matrix.
Each integration error is divided by `(Z_N c_2)^2`, so its outer
matrix denominator is `(Z_N c_2)^4`, as displayed. There is no
assertion that the physical Wilson-weighted off-diagonal vanishes.

**Exact finite polynomial norm.** All representations of labels
`0,...,13` in the complete source space are retained. Label parity
under the center sign equals the parity of `n-1` in the Bessel
coefficient. Therefore the even source group uses `n=1,3,...,13`
and the odd source group uses `n=2,4,...,14`. The full parity norms
are `[F(2r)+1]/2` and `[F(2r)-1]/2`.

The positive-integral expression for `I_{n+1}/I_n` has derivative
equal to a strictly positive variance. Higher-to-lower coefficient
ratios increase, including when restricted to either parity list.
The finite/full fraction consequently decreases. The final text
correctly first uses positive-series monotonicity to replace an
actual staple length by `6 beta_N`, and only then applies the
fraction estimate there. It asserts no fixed fractional loss for
an actual zero staple.

**All-period comparison.** The two exact endpoint fractions at
`r=84` are below `1369/1600`, and the full original trajectory has
`6 beta_N>84`. Adding the finite-star remainder gives exactly
`37/40+1/80=15/16`. The tensor-product bound on each sign group,
then Cauchy--Schwarz across the original groups, proves equation
(16). The elementary logarithmic comparison in (17) gives
`(15/16)^S<N^-276<q` for all original periods. This is strictly
smaller than the scalar budget in (10), and also than the first
nonnegative term in its unsimplified grouped version.

The conclusion is correctly limited to failure of the displayed
upper-error budget. A positive term inside an upper bound is not a
lower bound on the true signed error. Neither actual source-dependent
cancellation nor a different cutoff is excluded.

## Independent arithmetic and limitations

I independently wrote and executed `review_selected_link_parity.py`.
It uses direct factorial sums with 240 positive terms and rational
geometric tails, and obtains

\[
\begin{aligned}
\frac{804328959696280657086419}{10^{24}}
&<\text{even squared fraction}
<\frac{804328959696280657086420}{10^{24}},\\
\frac{854527651444157734034245}{10^{24}}
&<\text{odd squared fraction}
<\frac{854527651444157734034246}{10^{24}}.
\end{aligned}
\]

The script also checks the exact cutoff constants and source-pattern
counts. Its initial reviewer-only hard-coded value of `186627^2`
contained a transcription error. It was corrected to
`34829637129`, and the entire script was replayed successfully.
No inequality in the author's scientific proof changed.

Independent checker SHA256:
`86038ce9c36e03464e6a9bcf99b3f4d842022fb0fb239360dca2afeb18f8dff1`.

Independent receipt SHA256:
`9550fbfff9a10ce464d1d72833c1ee94c0b2764959438224fc1a4a3ab39c3bcd`.

These independent checks are review evidence, not new primary
scientific groups. They evaluate no complete original physical source
center, Haar source second moment, numerator endpoint, or determinant
margin.

**Decision:** accept the calculation at its stated all-period scope.
It supplies a stronger scalar error estimate and proves that this
estimate still fails the current-margin test at the inherited cutoff.
It completes no existing physical-tuning acceptance leaf. Preserve
the original sources, Pfaffian polynomials, both arcs, independent
histories, direct Ward branch, and ledger. Reviewed score remains
`1011/25=40.44`, with zero new completion credit.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
