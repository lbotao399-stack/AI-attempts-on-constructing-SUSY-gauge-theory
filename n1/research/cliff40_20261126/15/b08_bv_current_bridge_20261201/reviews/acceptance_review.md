# Acceptance and source-scope review

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
Issue149, task `cliff40-15`, original Wilson–Majorana B08.3, PR239.
Input: `890995fbbfb84c8b839ad648dcfa45799e28498f`.
Additional immutable input: `375d6163f41b28920b69e719b300b5aaa38eb3a5`.

**Decision: accept the five bounded results at their stated scope.
New completion credit: zero. The reviewed score remains
`1011/25 = 40.44`. The 40.45 target is not attained.**

This is an internal AI acceptance/scope review, not external human
refereeing or formal proof-system verification. I contributed the
numerator's full-readout strengthening, residual-square cancellation,
coherent-adjoint check and the eventual positive-endpoint strictness
implication. I also identified the possible explicit-budget obstruction
which `/root` and `/root/history_exchange` then derived. I do not supply
independent mathematical acceptance of those contributions. The
distinct whole-calculation reviews are
[the numerator review](numerator_review.md) by `/root/history_exchange`,
[the determinant review](determinant_review.md) by
`/root/conditional_witness`, and
[the conditional review](conditional_review.md) and
[the susceptibility-bridge review](susceptibility_bridge_review.md)
by `/root`, followed by
[the budget-obstruction review](budget_obstruction_review.md) by
`/root/conditional_witness`. Their disclosed prior contributions are
not independently accepted again in those reviews.

## What the accepted statements establish

| Calculation | Accepted conclusion | Unproved physical use |
| --- | --- | --- |
| Complete numerator | Exact one-sided decomposition, nonnegative independent-history term, full coefficient norm and sufficient same-mass sign inequalities. The existing frequency theorem makes its positive term strictly positive at the fixed positive endpoint eventually. | The actual complete residual is not proved smaller than the positive margin. Neither endpoint sign nor a finite-prefix sign theorem follows. |
| Complete determinant | Exact nonnegative energy-sum, energy-difference and equal-gap ordinary-current kernels, with the signed full residual and joint error Gram retained. | The actual determinant is not proved positive or nonzero by this decomposition; its sufficient remainder comparison is unproved. |
| Conditional core responses | At identity exterior, complete conditional means vanish while the actual magnetic face-response second moment is positive, also after multiplication by the full exterior inverse. Continuity excludes a positive uniform conditional reverse second-moment comparison. | This concerns the stated positive two-core replacement law. It excludes no comparison after actual exterior integration and determines no original signed Ward product. |
| Susceptibility bridge | Exact all-arc comparison of the same folded residual with complete ordinary source readouts at the neighboring time, followed by the imported actual absolute upper bound. | The original current-relative margin remains unproved. Equal limiting logarithmic rates do not compare the needed quantities at the additional scale displayed in the bridge. |
| Explicit-budget obstruction | On the compatible cofinal periods `N=3·2^j`, the new numerator threshold divided by the particular susceptibility upper budget tends to zero. That substitution cannot certify the sufficient sign condition eventually there. | This supplies no lower bound on the actual residual. Stronger absolute estimates, direct current-relative bounds, and an actual positive numerator remain possible. |

The two susceptibility results are analytic only. They add no
executable scientific group. The susceptibility, cap-coefficient
and positive-endpoint frequency theorems are existing upstream
inputs and receive no new credit. The obstruction retains the
compatible-cube hypothesis of the cap Gram estimate; its separate
all-spatial-period energy-gap conclusion is not substituted.

## Original source and normalization

The packet retains `3 divides N`, `N >= 36`, `t=N/3`,
`|m| <= 1/2592`, `g_N^2=1/log N` and `beta_N=4 log N`.
The original norm is `N^3 Z_N c2(t)`. Numerator and determinant
products retain their two separately integrated histories and the
original `Z_N^2` normalization. Common spatial momenta within one
transition are not identified between histories.

Every full spinor, clover leaf, temporal electric half, coherent
ordering, density derivative, Pfaffian coefficient and Wilson/cubic
contact remains in the imported source columns. The Clifford
identities keep their exact residuals; no restricted spinor or
momentum source replaces the original one. Equal-eigenvalue ordinary
current remains in `c2`, while its centered derivative is zero.
No limiting value of `coth` is assigned at an exactly zero gap.

Multiplication by `gamma_0` changes coherent-adjoint parity.
Consequently the two thermal orientations carry opposite residual
signs. The papers and bridge preserve this fact; the folded norm
is not renamed as one ordinary local selfcorrelator with the same
mark on both arcs.

The strict full-readout slope inequality is imported only at
`m=1/2592` for sufficiently large original cutoffs. Its scope is not
extended to the entire signed cap or to a finite prefix. The
conditional calculation also uses this fixed positive mass. Its
identity-exterior witness is an actual original gauge configuration;
its other colors remain in the Pfaffian and conditional integration.
The original two-core comparison error remains part of the
reconstruction. The conditional mean and its second moment are
not substituted for one another.

## Unchanged acceptance

I read the complete B08.3 and B08.3.3–B08.3.5 clauses in the pinned
ledger. B08.3.3 and B08.3.4 require actual strict original numerator
signs on the paired intervals, common coupling family and entire
declared required cutoff set. Their sufficient physical margins
remain unproved here. Positive reference kernels and conditional
certificates do not discharge those requirements.

B08.3.5 still requires actual regular masses with
`widehat_delta_N != 0` and `N |P_N/widehat_delta_N| -> 0` under
the original limiting quantifiers. This packet constructs no such
sequence. No uniqueness, bounded mixing, spectral gap, positive
determinant or exact-root requirement is added to the allowed
residual route. B08.4 and B08.5 remain separate obligations.
Already credited normalization, conditioning and common-zero
geometry are not counted again. No supplier for a different open
Wilson gate is claimed. Partial results receive no atomic credit.

## Executed verification and provenance

I read the three programs and replayed each with `python -I -B`,
without its receipt-writing option. All passed: **5 + 2 + 3 = 10
primary exact groups**. Standard output matched each frozen receipt
byte for byte, and each verifier hash was unchanged before and
after execution. Receipt checks, source checks and this replay are
not additional scientific groups.

The numerator and determinant fixtures test finite full-contraction
identities; they are not claimed to be physical transfer spectra.
The conditional verifier checks the actual admitted period-36
source witness, both nonzero source Fourier coefficients, both
exterior faces and all four spinor outputs. Its exact inverse
calculation does not evaluate a conditional Haar integral. The
all-length nonvanishing and positive-second-moment conclusion uses
the separately reviewed analytic inverse/support argument.

I independently checked all **15** provenance entries: eight local
original-source byte counts and Git blobs, and seven direct GitHub
readbacks at the immutable PR207 input, including their byte counts
and blobs. They match `input_provenance.json`. No physical or
conditional interacting Haar integral is evaluated by these
programs. The analytic bridge and budget obstruction have separate
mathematical reviews and no additional programs. Hosted workflow execution and
publication-tree integrity are separate checks.

## Exact reviewed science bytes

Paths are relative to the packet root.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `signed/full_spinor_endpoint_margin.md` | 11930 | `c7c71e7475d8a5d6a229dc34737cd24a541cafec54b51b3b2aa3236315eb6c1a` |
| `signed/verify_full_spinor_endpoint_margin.py` | 8095 | `5836aa47ad87853dc3054185ef2a18331b14929c79686939625aac925fa8c43d` |
| `signed/full_spinor_determinant_margin.md` | 14864 | `bde5a2241c73640dd9f199c4bd96944517ecb9eb4b0278e55d61f026cae97ded` |
| `signed/verify_full_spinor_determinant_margin.py` | 11441 | `cf5d7de67ce6a16b7cdc84f622a220c36e706528c0dfe22a947481e73ccc5a28` |
| `conditional/complete_two_core_mean_comparison.md` | 15496 | `9baf10b8a229044d7f6aa45ab8e43955bbc081fb9e35feb66afebd8a00a5b2ae` |
| `conditional/verify_complete_two_core_mean_comparison.py` | 10023 | `8de3c937b7c9a696bacf252e64139edc0e762049c30817bda71825342c9e8b2c` |
| `signed/complete_residual_susceptibility_bridge.md` | 9550 | `8ecd8e1cf47c30eb4e333a2f3443619c74ef5b66d12f5ff9d7389c14ba53d538` |
| `signed/absolute_susceptibility_budget_obstruction.md` | 7784 | `d811e45e83d6f3dfebac3a524d90970961d2801d7b6b2b7282a9f4730700f531` |

The distinct mathematical reviews are bound as follows.

| Review | SHA256 |
| --- | --- |
| `reviews/numerator_review.md` | `60bf0ef67de54b972f02f2422c1e8e69c64dacc3335919056e7d08e6f4994281` |
| `reviews/determinant_review.md` | `a49ddadd0c5dbc94bc2fb78edeabee8c69a93373f2f994882d00519e0af68f2c` |
| `reviews/conditional_review.md` | `f1dafa20bcdb7488e2f1675c457cf5d9178e0415ddbc4d62e27dc802bfec5e1f` |
| `reviews/susceptibility_bridge_review.md` | `09f519296b6c6fce3e8bb61718170446be3e9bc7d45bcd662f0a3b409c39664d` |
| `reviews/budget_obstruction_review.md` | `b4fae4ac8cc6f4cde31ea8a987beee9530a59654c145fc2acfbd60ede4a5abb7` |

This acceptance applies to these exact bytes and bounded claims.
Actual endpoint-sign and admissible-mass-sequence flags remain false.
No scoring, criterion or task-ownership file is changed by this review.
