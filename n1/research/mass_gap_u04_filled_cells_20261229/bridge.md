# What the lattice application must supply

For the [draft field](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5e0a80ac9646c4de27b73fde7bcdbe25926dc53e/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L54-L100),
use the actual $R$, the single physical profile and the prescribed
scalar on each copy. The [integrand](FilledLattice.lean) is gauge
density times the Berezin reading of the ordered shifted product.
The theorem `normalized` identifies the draft's `R.corr` **when the
shift is the actual expectation**. It does not identify the prescribed
local scalar with that expectation. For the production bound apply
`scaled` to the prescribed shifts first. The subsequent change of
shifts and division use their own estimates.

## Input for a fixed cutoff

The target of the remaining marked calculation is
`Representation R i N V f c P cells u` in [FilledNumerator](FilledNumerator.lean).
Supply the terminal reference probability, an integrable complex
reading $F$, and its integrated identity with
$e^{-u_t}$ times the actual undivided numerator. The reference space
can include all retained instruction data. The identity is an **equality**.
No absolute-value bound on the integral is included. For almost every
reference argument supply [a reading](FilledReading.lean). The closure
there allows limits of finite truncations with the same parameters.

One way to produce the finite readings is
[Sources.read](FilledConstruct.lean). In order of use the data are

1. **Label terms and one-group bounds.** Choose `Sheet` at each
   scale with the actual identifiers of terms, root incidences,
   nonnegative costs and original label sets. The
   [single-set input](FilledSource.lean) is at cover exponent three.
   For each support shell give the injection into the boxes with
   offsets, group numbers and original subsets. The inequalities
   are required for finite selections, including all contributions
   with the same set. A list-dependent constant will not work.
2. **Transport.** Start without cross terms. At sufficiently fine
   levels give a walk visiting one argument from each distinct
   group. The [source criterion](FilledDerive.lean) uses a width
   factor with physical separation at least width times $c$ and
   travel per cover unit at most width times $D_l^{-19/20}$. The
   activation scale can be increased if a physical reference level
   is needed. Set it before the two limits and use
   [Onset.plan](FilledPlan.lean). All hypotheses referring to that
   choice must then hold at every period under consideration.
3. **Actual step with flags.** Supply the linear term with only
   mixed input and the per-arity absolute majorants before paying
   for the larger radius. [Generated](FilledGenerate.lean) accepts
   [hit derivations](FilledTree.lean) recording the splits of the
   unmarked allowance and a root at each marked hit. A finite
   selection of outputs may use its own derivation. Alternatively
   [rawStep](FilledSheet.lean) takes the corresponding direct
   per-order estimate under the smallness condition. This second
   path also handles sums priced analytically without constructing
   a finite tree.
4. **Assign extracted entries.** Give [tickets](FilledTickets.lean)
   for the terminal single-group entries and the mixed entries at
   their levels. Two occurrences at the same root cannot have the
   same identifier. An array passed to the next step cannot be
   charged as a new scalar at every subsequent step. The [account](FilledAccount.lean)
   needs an upper bound on the number of roots that are used,
   not a choice of disjoint supports. It permits an overcount
   when two bounding families intersect.
5. **Scalar subtractions.** For singletons the prescription removes
   the full scalar. With one label per group and terminal level
   zero use [singleton_reading](FilledSeparated.lean). This has no
   scalar remainder hypothesis. For multiple labels in one group
   the [one-group lemma](FilledRemainder.lean) starts after the
   Taylor remainder estimate of Products §4. At a positive terminal
   level include the lower pending terms in the scalar account.
6. **Evaluation in the original order.** For a selected subset of
   exponential and packing factors, give an ordered contraction.
   [OrderedActions](FilledConstruct.lean) accepts a possibly
   different initial vector, order and phase on each term. Its
   [action bounds](FilledAction.lean) concern a single factor at
   a time. Unmarked terms need one common absolute allowance for
   the background. Zero is allowed for a forbidden order. The
   square-free test and the union of labels are checked before
   the factorial average. Alternatively the directly grouped
   [Terms](FilledPacking.lean) suffice when the unmarked contraction
   was bounded after summation.

## Matching a physical schedule

The input $P$ comprises a calendar, one onset and one small radius.
Use $D_l=a_0/a_l$ with the **physical** spacings in this formula.
The calendar hypotheses on $\log D_{l+1}$, $\log(4(1+T_l))$ and
$P_l$ follow in the notes from subpower step growth. In Lean these
remain concrete bounds to supply along the selected calendar,
including the finitely many early levels. The bounds on terminal
volume per cell and labels per cell belong in `Data.v` and `Data.k`.
Use `Data.u` for the logarithmic **upper bound per cell** on the
unmarked background after normalization. It is independent of the
removed scalar `u` in `Representation`, which may depend on both
cutoff and torus.

The representation is deliberately an interface. Existence of some
representation of a complex number is not evidence that a physical
trajectory has been constructed. To close the physical leaf one must
derive the required data or an equivalent local estimate for the
actual marked law, with the prescribed scalar and a normalization
also used by the vacuum proof. Neither taking $u$ artificially
large nor choosing new intensive constants after seeing a torus
would supply this comparison.

[Source map](sources.md) · [Computation of the price](proof.md) · [Scope](README.md)
