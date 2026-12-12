# Independent acceptance of the complete first-lift envelope and full-collar locality

12 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root`.
Authors: `/root/overlap_progress` and, for the full-collar strengthening,
`/root/pending_pr_audit`, both ChatGPT GPT-6 Astra Pro.
Issue #305; task `overlap-adjoint-20261205`; C14/C15 supplier.
This is a distinct-agent, same-model-family internal AI review.

**Verdict: accept the complete first-lift result at its stated domain.**
This review independently covers Sections 4--5, which the other reviewer
helped develop, as well as the source identity and normalization.
It does not certify the interacting C14/C15 gates or change their scores.

Reviewed files:

| File | Exact Git blob |
|---|---|
| [all_source_first_lift_envelope.md](all_source_first_lift_envelope.md) | `00c51c9ee871d9667cdcf42cfedfa35d1a6a4d99` |
| [all_source_first_lift_envelope_check.py](all_source_first_lift_envelope_check.py) | `544ed6d9f78a37e6d56772f15bcbb805ded9e26a` |

## 1. Physical inputs and source identity

The reviewer read the physical kernel, the two complete first-lift gap
reviews, the previous local-action proof, and the actual Definition E and
Lemmas A--C in `claude_donor_transfer/shop_inputs.md`. All seven input
blob pins in the proposed note agree with the immutable main tree at
`64c71169bc8e64d511c79e6a0814c296cbf57b78` and their local file bytes.
The original `gauge_weight.md`, blob
`b48862a87ad76d1e70707bb647f582671a73238f`, was read directly: its closed
support has fundamental plaquette chord at most `1/120`, hence adjoint
chord at most `1/60` and the original full Wilson-sign gap at least `1/2`.
The polar identity was also read in `plaquette_low_mode_count.md`, blob
`eabdc56e95619b72c8ac73711bea90fe9a2a365f`.

The 81 disjoint root-tree rows have coefficient `1/9`, giving the
full coisometry and charge compatibility. The physical retained mean is
`Q lambda/sqrt(3)`, while the kernel precision is three. These give the
fine lift `D_m+Q^TQ`, the scalar `3^(-6V_c)`, and the retained skew
precision `3C'D'_m`. Here `C'` is the unit coarse charge matrix; the
note explicitly distinguishes the other notation used in the repaired
B08.5 note.

For left-placed original odd sources, completing the positive Gaussian
gives the positive mixed term `sqrt(3) eta^T G_m Q^T chi` and the contact
term `eta^T G_m C^(-1) eta/2`. The saturation identity is taken before
the fine integral and holds even when the original vacuum Pfaffian
vanishes. The lifted Gaussian is nonsingular; the original one need
not be. No replacement of its original source polynomial is made.

The complete first-lift form gives
`||G_m Q^T||<=sqrt(156)` and `||D'_m||<=1/2` without using `D_m^(-1)`.
For the full joint source matrix, the scalar block norm bound is
controlled by diagonal entries `3/2,156` and off-diagonal `sqrt(468)`.
The exact check

\[
(159-3/2)(159-156)-468=9/2>0
\]

proves the bound `159`. Pfaffian congruence and the exterior row Gram
determinant then give `159^k` times the row volume, without a pairing
factorial. All fixed source orders and mixed derivatives are included.
The positive gauge-fiber mixture preserves that envelope only with
the displayed lifted scalar as denominator.

## 2. Independent check of the full-collar complex tube

The radius `rho=2^(-48)` is around every field in the original closed
fundamental collar, including all its sectors. Each oriented adjoint
matrix is an independent complex coordinate. On the whole tube,
the eight-hop perturbation bounds are

\[
\|\delta H\|\le8\rho,\qquad
\|\delta(H^2)\|\le120\rho.
\]

Combining these with the real spectral interval `[1/2,49]` verifies
the full sign-series contraction `1-2^(-10)`. Telescoping every power
gives exactly the stated sign perturbation coefficient `215552` and
massive-operator coefficient `107776`. The complete degree-eight cell
paths give `||delta Q||<=255 rho` and Gram error less than `511 rho`.
Their sum is below `2^18 rho`, proving the inverse and joint-matrix
perturbation budgets in (22)--(23). In particular the complex joint
matrix norm is below `160`.

The skew continuation in (20) is necessary when opposite complex
ports vary independently. It is holomorphic, equals the original
operator on every real profile, and retains the complete raw matrix
and its transpose. The derivative claims in (24) are now explicitly
centered at real profiles, where the radius `rho/2` circle is contained
in the tube. That centering qualification also appears in the final
scope statement. No derivative bound at an arbitrary boundary-near
point of the full tube is inferred.

## 3. Independent check of both support-cardinality estimates

Definition E controls connected support size, not only path distance.
The proof of the inherited regrouping lemma was checked directly:
its small-support sum has finite range and operator contraction,
whole-site row pieces live on the corresponding balls, and the
complete complementary tail is retained in the weighted norm.
Both row and column counts have the factor `12|B|`. The argument
is valid on a finite torus because its balls have no more sites than
the displayed infinite-grid bound.

For the initial sign, the primitive pieces give `||H||<=204` at
rate `2^(-5)`. The first lemma application uses

\[
(\kappa,w,L,d)=(2^9,2^{20},2^{30},2^{-216}).
\]

Its ball bound is `2^208`. The small-piece power contribution has
binary exponent at most `213-2^9`, and the far-tail contribution
has exponent at most `20+9*2^20-2^24`. Each is at most `1/8`.
Thus `q<=1/4`, the complete power sum is at most `2^236`, and the
full sign norm is at most `2^240` at rate `2^(-216)`.

Each complete physical cell gives a rectangular `Q` piece with
weighted row and column bounds at most `432`. Products of these
pieces have connected unions because they share an intermediate
endpoint. The charge and transpose terms give the stated lift norm
at most `2^245`. Independently, the full real form implies

\[
L_m^\dagger L_m\le2\operatorname{Re}L_m,\qquad
\|1-L_m/2\|\le1-1/624.
\]

The complex perturbation is at most `2^(-31)` in this last matrix,
so the same contraction `1-2^(-10)` is valid on the full tube.
The second lemma application uses

\[
(a,\kappa,w,L,d)
=(2^{-216},2^{250},2^{24},2^{260},2^{-1152}).
\]

Its ball bound is `2^1144`. The two power contributions have binary
exponents at most `1149-2^13` and `24+250*2^24-2^43`; each is at most
`1/8`. The complete power sum is therefore at most `2^1176`.
The inverse and half-logarithm bounds `2^1175` follow from their
actual convergent series, with every term retained.

The logarithm branch agrees with the physical Pfaffian. The straight
matrix path from the identity to `L_m` stays in the contraction domain
and keeps its product with `C` skew and nonsingular. Starting at the
original orientation, the Pfaffian derivative equals half the trace
of the logarithmic derivative. This also retains the scalar constant
`-6V_c log(3)`.

For anchored scalar supports, connectedness and the row bound give
`12 h(d/2) 2^1175`. The original exact sphere-count function satisfies
`h(c)<=2^13 c^(-4)`, giving `2^5804` before the kernel constant and
`2^5805` after it. The full joint quadratic matrix has row and column
bound `2^1198`. Counting at most 24 joint coordinates at a fine site
and applying the original Lemma C gives the stated anchored derivative
bound `C'_N 2^5828`. These constants are large but finite, explicit,
and independent of volume; they are not claimed to be small iteration
parameters.

## 4. Reproduction and remaining physical estimate

The reviewer independently read and ran the exact checker. The initial
replay passed; the final checker changed reporting labels only, to
distinguish per-pair vacuum coefficients from their six-pair tensor
products. Its three complete exterior fixtures include a singular
original precision. Nine sign/normalization negative controls fail
as intended. The separate 81-site calculation checks every spin/color
entry through the full tensor identity. Both integer budgets pass.
The tensor polynomial identity is not a claim that billions of
coefficients were enumerated. These checks verify finite algebra and
integer inequalities; the uniformity argument is analytic above.

The accepted estimate supplies a complete source envelope and actual
support-cardinality locality for the fixed-gauge first-lift suppliers.
It does not identify the lifted scalar with the terminal physical
partition function. It also does not bound a local logarithm after
the full gauge-fiber integral, the generated higher interactions in
the next physical norm, or those quantities at arbitrary depth.
Those are still the quantitative C14/C15 obligations on the same
physical trajectory. No new grade or score follows from this review.
