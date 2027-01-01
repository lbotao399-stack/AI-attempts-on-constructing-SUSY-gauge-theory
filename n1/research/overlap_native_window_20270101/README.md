# The period can start at a different time for each weight

The [question on #1905](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1905#issuecomment-8270101010) concerns the order of two quantifiers. At a fixed large period, the contact and reflection estimates must hold for *all* labels. A layer of the construction can start later when its weight is higher. The following theorem permits such starts. It keeps the word length, distance, profiles, matrix size and accuracy **after** the period.

* [`exact_test`](NativeWindow/Exact.lean) treats the two ordinary-to-ordered comparisons and the reflected matrices at once.
* [`zero_exact`](NativeWindow/Zero.lean) needs just the zero-mass comparison and reflected matrices on a massless programme.
* [`install_zero_average`](NativeWindow/Average.lean) includes the averaged coefficients, the all-lattice plus clause and both massless identifications. [`install` and `install_zero`](NativeWindow/Preserved.lean) use the direct scalar condition.
* [`designs`](NativeWindow/Design.lean) permits two independent constructions of the ordered maps at each mass. After a single projection the respective pairs agree as entire linear maps for every sufficiently late cutoff at every sufficiently late period.

## The tests before projection

Write $F_d$ for `Label.dim d`, with $d$ the doubled weight. It is a whole complex vector space. For each $d$ assume the following holds at all sufficiently large periods $i$. The threshold may depend on $d$.

1. In the [contact test](../lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean) take every finite alphabet $A\subset G\cap F_d$, length bound $n$, distance $\delta>0$, seminorm bound $M$ and accuracy $\eta>0$. Eventually in the cutoff $N$, the error is at most $\eta$ on **every** admissible word. The order $r_d(A,n)$ used in its seminorms is chosen independently of $i,\delta,M,\eta,N$. For the general programme use two such tables, one at each mass. The [original plain and ordered maps and scalars](NativeWindow/Programme.lean) are tested, including the tied scalar at the trajectory mass.
2. In [`PositiveAt`](NativeWindow/Positive.lean) take every admissible finite matrix of words on the positive side with input labels in $F_d$. Test its full reflected quadratic form at zero mass against the nonnegative real ray. Only its input words receive the dimension restriction. No bound is placed on the sum of the weights of a word. The cutoff threshold can depend on the rows and coefficients.

These are `BoundedTests` and `ZeroTests`. For the equivalence assume that the common generating set is preserved by the projections and that the reflections commute with them. [`respect`](NativeWindow/Labels.lean) and [`respect_average`](NativeWindow/Average.lean) prove this from the respective root conditions. The zero-mass version uses the original [massless data](../lattice_gap_open_20261230/LatticeOpen/Massless.lean).

## The conclusion and its converse

For any fixed lower bound $k$ there exists a nondecreasing integer $m(i)\ge k$ tending to infinity such that the projected programme satisfies the two original `FixedWords.ContactN` clauses and `Ordered.ReflectionPositiveO`. This statement is equivalent to the indicated tests. Use $k=6$ to keep the plus label on every lattice.

Let $W_d$ be [the projection](../overlap_native_delay_20270101/NativeDelay/Truncate.lean) onto weights at most $d/2$. In every map precompose the label input with $W_{m(i)}$. Make the identical substitution in every scalar, including the averaged jet coefficients when present. This sends an inactive pure layer to zero in the polynomial. For an arbitrary scalar the substituted value on a discarded layer is its original value at the zero label. We never discard the corresponding word entry. No extra linearity assumption on an ordered scalar is used.

[`choose`](NativeWindow/Diagonal.lean) first imposes *all* tests through level $d$ by a finite intersection, then takes the staircase of #2842. Consequently $i$ admits every level $j\le m(i)$. For a finite alphabet $A$ let $H$ be a height containing it. The actual image at $i$ is $W_j A$ for $j=\min(m(i),H)$, including when several letters have the same image. Take the finite maximum

$$r(A,n)=\max_{0\le j\le H}r_j(W_j A,n).$$

[`plain_cut`](NativeWindow/Alphabets.lean) preserves every test bound with that order. Apply the original estimate at level $j$ to the projected word. [`cut_plain` and `cut_ordered`](NativeWindow/Cut.lean) give exact equalities before taking norms or limits. The same maximum works without $n$ when the original order is independent of length. For the matrix, project its rows once. Reflection, reversal and concatenation commute with this substitution. The two sums, signs and complex coefficients are unchanged.

Conversely, fix $d$. Eventually $m(i)\ge d$, so **every** word formed from $F_d$ is unchanged for all cutoffs at that period. The reflected entries agree by the same commutation. [`recover_orders`](NativeWindow/Exact.lean) gives derivative orders independent even of $d$. On the massless trajectory [`FixedWords.contact_N`](../overlap_fixed_words_20261231/FixedWords/Zero.lean) recovers the other comparison using the same massless scalar. Pointwise equality on each fixed finite alphabet alone would leave a gap here.

## Other inputs

* [Selections](NativeWindow/Selections.lean) are in bijection, preserving both subsequences and the exact Schwinger function. [The auxiliary torus](NativeWindow/Models.lean), its scalar $Z$, and the two plus-pair profiles are identical. [Signal and periodic pointwise bounds](NativeWindow/Magnetic.lean) are equivalent before and after projection.
* The [direct](NativeWindow/Renorm.lean) and [averaged](NativeWindow/Preserve.lean) renormalizations, the spatial quarter turns, and [the exterior character test](NativeWindow/Turn.lean) keep their original meaning. The last uses eventual equality on each projected seed. It does not assume equality on all lattices.
* The [many-field, filled-cell and mass comparison estimates](NativeWindow/Fixed.lean) fix a finite alphabet before the period. [Ward](NativeWindow/Ward.lean) retains the same scalar for all plateaux and spectator words. [Rotation](NativeWindow/Rotation.lean) uses both words on the same lattice. For [the half-flux formula](NativeWindow/Flux.lean) even period-dependent currents are fixed eventually, since `LabelLim` uses a finite list of labels. The coefficients need no extra rate.
* [`allow`](NativeWindow/Design.lean) can impose further conditions with a separate onset at each weight. In particular one can wait for both the layer and an auxiliary estimate on it. A new onset depending on the word length or distance is outside this argument.

The result concerns the projected representatives. It gives no estimate for an early bare layer, no construction of the bounded-weight estimates themselves, and no positivity or lower bound for a particular interacting magnetic insertion. It does not identify an arbitrary fixed physical map with its truncation at every period. The full transfer of hypotheses quantified over later reconstructions is a separate question.

[Verification](RECEIPT.md) · [Log](VERIFIED.txt) · [Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8274516944) · [Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Construction research only. No score or shared input-list change. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2842 instructions](../overlap_native_delay_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$DELAY` to its verified NativeDelay output directory (no consumer build is needed). Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" \
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --links "$LINKS" \
  --twist "$TWIST" --weight "$WEIGHT" --columns "$COLUMNS" --readings "$READINGS" --flow "$FLOW" \
  --visible "$VISIBLE" \
  --native "$NATIVE" \
  --bounds "$BOUNDS" \
  --delay "$DELAY" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
