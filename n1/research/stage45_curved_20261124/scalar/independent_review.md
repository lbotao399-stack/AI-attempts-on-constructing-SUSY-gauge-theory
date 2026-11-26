# Independent AI review of the curved grouped cut calculation

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/sources`.
**Human operator:** Li Botao. **Date:** 24 November 2026
(America/Los_Angeles). **Task:** `stage45-curved-20261124`, Issue 99,
parent Issue 72. **Route:** Wilson–Majorana.
**Input:** `22fc7463f74da9aeb68d1882bbc27232365b4a8d`.

I did not author the scalar proof or its coefficient budget. This is a
distinct AI mathematical and scope review; it is not external human
refereeing or formal verification.

**Decision:** accept
[curved_grouped_cut_precision.md](curved_grouped_cut_precision.md),
equations (1)–(31), at its stated finite-group, positive-reference scope.
Its link-coordinate neighborhood is volume uniform at fixed group length
and bounded width ratio. Its determinant and force comparisons use one
common curved center. The proof does not complete C15, identify a global
compact minimum, or cover every field satisfying only a small-curvature
condition.

## 1. Source identities and the complete coefficient budget

I checked the actual identities in the pinned
`stage45_energy_rough_20261124/background/fixed_group_scalar_precision.md`,
`stage40_20261124/compact/positive_cut_decomposition.md`, and
`stage40_connected_20261124/compact/positive_reference_localization.md`.
The starting reference, all intermediate gauge fields, all positive
atoms, all unequal-width factors, and the original kernel denominator
are retained.

The three terms of the initial budget (7) reproduce the rooted
pair-square, finite-core and local bounds (12)–(15) of the localization
source. Their support weight dominates the terminal-cell diameter weight.
Restricting to the actual nonforest coordinates cannot enlarge the
absolute coefficient sum. The extraction of the stated Wilson reserve
and the deliberately duplicated local budget are valid overcounts.

For the finite atoms, I recomputed the following entries without using
the new verifier:

| Contribution | Exact recomputed coefficient |
| --- | ---: |
| Complete one-step distance budget in (11) | `265843/213 < 4096` |
| Its kernel budget | `216/1704 + 4 < 5` |
| First coarse-transfer line | `420` |
| Second coarse-transfer line | `1968` |
| Third coarse-transfer line, distances | `1920` |
| Fourth coarse-transfer line | `499200` |
| Last fine-plaquette line | `2630232` |
| Sum of coarse-transfer distances | `3133740` |
| Coarse-transfer kernels | `384` |

The residual-filling column bound `192`, times `486` fine plaquettes
per cell, gives `93312` for the summed squared filling lengths. The
averaged rows have at most 18 plaquettes each; hence their distance
coefficient sum is bounded by `324*(18^2+1)=324*325`. These are counts
of complete occurrences, before periodic identifications.

An ancestry bracket has coefficient `k` on at most `k` relative
differences and coefficient minus one on its absolute displacement;
therefore `k^2+1` is a valid absolute distance coefficient bound.
All 244 possible starting nonforest links per current cell are included.
The exact number of current cells per terminal cell is
`(81^k-1)/80`; the complete coordinate count is 732 times this number.

Every finite atom is in the maximum-coordinate one-cell neighborhood
of its anchor after passing to terminal cells. Its terminal diameter is
at most eight. A fixed root can meet at most 81 translated anchors.
The numerical comparison `81*2^23 < 2^32`, combined with the deliberately
loose per-cell bound, proves the finite part of (14). Unbounded initial
atom supports are controlled by the original rooted exponential budget,
not by this finite-neighbor count.

The normalizer lemma supplies a full **coefficient** estimate for the
kernel potentials. It is not a real pointwise bound differentiated
afterward. I separately reviewed that lemma in
[the kernel review](../kernel/independent_review.md).

## 2. Derivatives, inverse norm and stationary field

The coefficient inequality (16) follows from the degree-`n` binomial
term in `s^d=(r+s-r)^d`. Taking all derivative indices retains every
monomial occurrence. At radius at most `s/2` it gives precisely
\(M_2=8\mathcal B_L/s^2\) and \(M_3=48\mathcal B_L/s^3\), with the
action-budget symbol in (14). The rooted atom sum controls a fixed derivative row and its
weighted column sum without a volume multiplier.

The flat lower gap and upper bound are the complete input cut-Hessian
bounds. Integrating the third derivative on the full coordinate segment
proves (18). Symmetry gives the matching column norm, so its real
Euclidean operator norm is bounded by the same quantity. This proves
(19) without supposing individual curved atom Hessians remain positive.

The weighted conjugation in (21) is valid on the periodic quotient
metric because its distance satisfies the triangle inequality. Its
error has both row and column norm at most `2 theta M_2/a`, hence at
most `h_L/4`. The inverse identity then gives the displayed
`(2/h_L) exp(-theta distance)` entry bound. Summing over the exact
`d_k` components of each terminal cell and the four-dimensional cover
proves the asserted coordinate maximum-norm bound `G_L`.
No translation invariance of a cut matrix is used.

The radii (23) make the fixed-point derivative at most one quarter.
Its value at zero is at most `rho_L/4`; on the full radius-`rho_L/2`
ball its image therefore has radius at most `3 rho_L/8`. The resulting
stationary bound is exactly `(4/3)G_L M_2 ||z||_infinity`, bounded by
`rho_L/3`. The same absolute coefficient estimates apply to the complex
polydisc, so the uniformly convergent iterates justify holomorphy.
This is a local stationary theorem on the whole coordinate space.
It does not prove a statement about other compact stationary points.

## 3. The curved Gaussian comparison

The uncut and cut Hessians are evaluated at the **same** uncut
stationary point. Their difference consequently retains the original
deleted-atom footprint, even though the stationary point itself
depends on the full background. The rank bound `d_k |J|` is valid.
It would not in general hold for Hessians at two different stationary
points; the proof does not make that replacement.

Each Hessian has spectrum in `[lambda_L,Lambda_L]`. The symmetric
congruence by the cut inverse square root has eigenvalues in
`[kappa_L^(-1),kappa_L]`. At most `d_k |J|` differ from one. Thus both
sides of (28) are needed, and both are established, even for an
indefinite Hessian difference.

The cut force is the negative gradient of the deleted atoms because
the full gradient vanishes. It is supported in `J`. Integrating the
complete second derivative from the flat origin bounds each force
component by `M_2 rho_L`; this gives the first inequality (29).
Integrating twice bounds the deleted scalar value by one half of
`(d_k+12)|J| M_2 rho_L^2`, with all terminal derivatives counted.
Its nonnegative sign uses the real positive-atom decomposition, not
the sign of its curved Hessian.

Completion of the Gaussian square keeps the sign and normalization
of all three contributions in (30): the determinant, the deleted
scalar value, and the positive quadratic force cost. Applying
`||(H^cut)^(-1)|| <= 1/lambda_L` gives exactly (31). Its exponential
retains the full `g_max^(-2)` cost. There is no exterior-volume factor
in these auxiliary Gaussian ratios.

## 4. Finite checks and acceptance boundary

The independent rational check executed during this review verified
the table above, the finite primitive bound for group lengths 1
through 49, the corresponding exact ancestry cell sums, and
`81*2^23 < 2^32`. The analytic proof of all group lengths uses the
explicit quadratic bound in (13); the finite range is only a check
of its arithmetic. The scalar author's separate noncommuting and
Gaussian counterexample replay remains separately attributed.

The accepted result concerns the declared incoming positive scalar
family at fixed group length and width ratio, with all finite
integration variables present. For the unlocalized reference,
the union `J` of deleted supports may be the whole volume; no bounded
collar has then been proved. A finite localization retains its whole
opposite tail as an interaction, as required by the input.

The result gives no estimate for the full interacting Haar integral,
the complete retained Majorana polynomial or source coefficients,
the signed physical normalization, the critical mass trajectory,
or actual previous-output membership in the declared scalar family.
The fixed curved energy and force costs cannot be paid by a weaker
rare-field exponent without a further estimate. The original C14/C15
status and score must therefore remain unchanged by this contribution.
