# Review of simultaneous spectral measurements in the original source law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap, XuGap U1.U08 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC.

**ACCEPT for the finite statements below.** I examined the twelve
added Lean modules from **c319748c58608fe413289fcee5ff6ab1f58c6b62**
through **bdec942024ed74495c9635f20b0ff64d6e5cd7c4**,
repository tree **a12fd9ea10e33136e1c3c1231ad6d675eede7337**.
The spectral directory changed from tree
**f4f06915223fe8232925a128f1bae21f69779474** to
**5caad39a7a3956f5b4671fd646ba3ab6e0adfaaa**.
I matched the [preceding review](spectral_marked_review_dec28.md)
**ea9102498a71f5cbb692d5121f673f63f5860989**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| UnitHeightRow | 04b9094c56ea6d48eadaa6c9d3e8c1be11940626 | 6 |
| CoordinateWords | 2eca18be16bab802d90f17db4e933827790989b9 | 7 |
| TensorBessel | 2ca83682d1b4afabdec231c9a44d3d980999f348 | 2 |
| SpectralWords | 23adc5486a43a63bb4d207584c4d7cb64886e6ca | 7 |
| TensorVariation | 90f1b983c089604dd7ee2c0e3304403286cc6ee9 | 3 |
| BorelFamily | f022fbf5d6f6daea3f876664ed451ca4ba379b79 | 7 |
| BorelTensor | 3b5b6450417a5b17d999dbaf5539f83ace4eb7ee | 5 |
| CoordinateTail | 397f733edc3f89c0f818b48cb22c939f20df90df | 4 |
| ExactThreshold | 5ce3505389d8aaf04845bfb432299d573aedf2a0 | 6 |
| TraceTree | 9a6bfc84e2b7f7094a7991d76205b50b72fc58ae | 5 |
| PositiveTensor | 2d4d3fdf6ae375696ceb303db503ec8611ba7f63 | 5 |
| GeneralTensor | 8ac28798d03a8b8c9e8a548245ce561198ca55cb | 5 |

## Which coefficients are controlled

Fix the actual finite four-seam massless adjoint half-overlap
regulator. Use periodic SU(2) links, even positive side, product
Haar $\mu$, original Wilson and collar density $\rho$,
$p_0$ the vacuum coefficient, $\mathcal Z=\int \rho p_0\,d\mu>0$,
$h=\rho/\mathcal Z$. Write $\widehat W_U=h(U)W_U$ for a weighted
exterior source functional in left-source order. The grid uses
the full distinct squared heights $s=c^2$ of $D^\dagger D$ on
$\rho\ne0$, including zero when present, with whole projections
$E_s$. Off support the grid is empty and the weighted functional
vanishes.

For a marked list $x=(x_1,\ldots,x_k)$ and tail $l$ the
multiVariation integrand is
$$
 V(U)=\sum_{s_1,\ldots,s_k}
 |\widehat W_U(x_1 E_{s_1},\ldots,x_k E_{s_k},l)|.
$$
The sum is over **ordered tuples with replacement**. For $k=0$
this is $|\widehat W_U(l)|$. The definition of front composes
with left multiplication. Iterating it preserves the order of
the prefix and the untouched tail. Each slot can be recovered
by summing its **complex coefficients before absolute values**,
using [first_resolve](WordResponse.lean)
**0f94e4009510e1d4527477b9b7c66c1889191698** on the functional
with the preceding rows already inserted. The variation only
bounds the modulus after recovery. Repeated input rows can
give positive variation even when the uncut word vanishes.

ExactThreshold formalizes the three parts for the original
weighted first slot at $\delta>0$. The separate origin, the
punctured $0<s<\delta^2$ and the high $\sqrt{s}\ge\delta$
are disjoint, with equality on the high side. The extra
hypothesis on the generic origin summand when zero is absent
is discharged for actual readings. The asserted decomposition
of absolute prices specializes to the centered two-slot word.

## Product norm, measurability and integration

Define
$$
 R_k(U,l)^2=\sum_{i_1,\ldots,i_k}
 |\widehat W_U(e_{i_1},\ldots,e_{i_k},l)|^2 .
$$
All ordered original coordinates occur, without a factorial.
A zero projected row has zero direction. For a nonzero projected
row divide by its own length. In the bilinear pairing with a
response $y$, projection of the dual row uses $\overline y E_s$.
The [spectral energy estimate](SpectralBessel.lean)
**362d8ffb8427b2b2e8f04b69a0c7bd101fa212ac** thus bounds the
sum of squared direction pairings by $\|y\|^2$. Sum over the
remaining coordinate tuples and use Cauchy–Schwarz against
the projected lengths. Induction gives
$V(U)\le(\prod_j\|x_j\|) R_k(U,l)$ with no height count.
No spectral inverse, singular spacing or vacuum denominator
enters this argument.

The [row type](../mass_gap_u02_finite_measure_20261228/PhysicalDomain.lean)
**876f2ddb0d6204047426a30a865532a1ac807ff8** allows each row to
depend measurably on the same gauge draw. The lists have fixed
lengths and the input rows are fixed while summing a height tuple.
The proof of Borel measurability allows both lists to vary with
the draw. Measurable prepend preserves fixed-word measurability
by coordinate expansion. The induction uses the projection
representative along each measurable height choice, replacing
it by the physical projector only at active heights, then the
[measurable sum](BorelTotal.lean)
**c9a571436d8daa64026b96da5aeed089d289f4b1** at each step.

The integral statements require $\prod_j\|x_j(U)\|\le L$
on $\rho\ne0$ for a nonnegative constant $L$. They fix $l$.
With FiniteReading for the weighted functional, the coordinate
tensor has continuous norm and is integrable by compactness.
For arbitrary fixed spectators, general_tensor_integral gives
integrability of $V$ and $\int_S V\,d\mu\le L\int_S R_k\,d\mu$.
The [source certificates](../mass_gap_u02_occupied_20261228/PolynomialReading.lean)
**782949e203221ac28f1a959d1079968ed48c5cde** supply both raw
and centered families. An extra measurable spectator can be
included among the projected rows and recovered at coefficient
level, with that enlarged list's cap and tensor cost.

## Positive centered envelope

For fixed chiral spectators of either sign, let $P_U(A)$ be
the nonnegative centered paired reading and
$M(A)=\int_S hP_U(A)\,d\mu$ the
[paired integral](../mass_gap_u02_occupied_20261228/PairedWeight.lean)
**b6bcdd9d8348653b98657ce092d0f632bd51e3b1**.
Use $TF(A)=\sum_i F(e_i::A)$ with each
[signed coordinate](../mass_gap_u02_occupied_20261228/CoordinateLine.lean)
**354e0385bbab9e9bb80e3e748386e013a8533b5d** included.
Expanding traceRadicals in positive_tensor_integral gives
$$
 \int_S V\,d\mu\le L
 \sum_{j=0}^k {k\choose j}
 \sum_{A\sqcup B=l}\sqrt{(T^j M)(A)(T^{k-j} M)(B)}.
$$
The split assigns each spectator occurrence once and keeps
the subsequence order, including repetitions. I checked the
[weighted square](WordPairSquare.lean)
**8de24089cd72acb699c53c0c9fbc09f526a23ca5** at degree zero
in the marked list. The last coordinate before the tail is
assigned to exactly one side at every induction step. The
binomial multiplicity counts these choices. Coordinate sums
precede square roots. Subadditivity splits the assignments,
then [first-moment integration](PairIntegration.lean)
**c678a9f60ca657feffc96961cf0d1437a31924c8** applies separately
on every branch. The two factors share the same restricted
measure and normalization. The square contains $h^2$, leaving
one $h$ after the root. There is no conditional normalization
on $S$ or independence assumption. The formal sets are
arbitrary restrictions, with measurable sets for event readings.

## Independent replay and diagnostics

I extracted sources via git show into a clean overlay, checked
the 250 U01 and U02 sources and all 45 prior spectral modules
against the previous review builds, and reused those compiled
imports. Package revisions matched manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. I ran
Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in UnitHeightRow CoordinateWords TensorBessel SpectralWords \
           TensorVariation BorelFamily BorelTensor CoordinateTail \
           ExactThreshold TraceTree PositiveTensor GeneralTensor
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All twelve passed. I matched 62 distinct theorem names to 62
reports, each listing only propext, Classical.choice and
Quot.sound, and matched the author's logs. Separately I ran
Lean with --trust=0 -j1 --stdin over this overlay. My scratch
checks restored an arbitrary slot after a prefix, proved full
complex grid recovery for weighted words including off support,
and bounded the recovered norm by multiVariation. These three
reports had the same axiom set. They are independent checks
outside the twelve-module submission.

Using OPENBLAS_NUM_THREADS=1 python3 -I -B -W error - with
NumPy seed 281814, I tested 64 eight-coordinate paired blocks
including singular and degenerate cases, with zero through four
marked slots. I used exterior centered coefficients, raw
Pfaffian minors, and rows with reciprocal rescalings. All 9,216
uncut reconstructions and 3,330 individual slot recoveries agreed
within $8\cdot10^{-15}$. There were 704 positive variations
with proportional first rows and zero uncut coefficient.
I checked 28 trace expansions through three slots by direct
enumeration of the ordered splits, with largest discrepancy
below $8\cdot10^{-11}$. Over 16 restrictions of a finite law,
2,304 Hilbert–Schmidt and 896 positive integral bounds passed.
These are numerical diagnostics of the algebra only.

**Limits.** The result controls simultaneous projected source
slots at fixed regulator. A row selected in reaction to a
summation index, multiple inverse spectral lines, or a general
raw positive paired estimate would require additional arguments.
The ordered response norms and repeated paired traces still
need bounds along the physical sequence, including the relevant
rough and small-height restrictions. This review makes no
claim of U08 completion, mass gap, grading or external refereeing.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
