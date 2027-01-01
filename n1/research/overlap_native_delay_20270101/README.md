# A uniform lattice map from estimates at individual periods

The original [renormalization bound](../lattice_gap_statement_20261229/LatticeGap/Limit.lean#L69-L78) uses one constant for all periods and cutoffs. In the [positive mass contact problem](../lattice_gap_dag_20261229/LatticeDag/Ordered/Root.lean#L33-L46) this has been an obstacle to using estimates at one period. [Theorem `in_slots_iff`](NativeDelay/Basis.lean) characterizes exactly when these estimates suffice, allowing one cutoff delay at each period and doubled weight. It applies to the full raw coefficients on the original lattices. Neither the trajectory nor the order of limits changes.

There is a separate [question about the period preceding the labels](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1905#issuecomment-8270101010). [`common_iff`](NativeDelay/Common.lean) handles that stronger order. [`distinct`](NativeDelay/Failure.lean) separates the two orders even for genuine symmetric polynomial maps on the smooth quotient. [`two_windows`](NativeDelay/Apply.lean) gives a joint repair for **agreement of maps** when only the weaker order is available. Section 4 specifies exactly what still needs a physics argument.

## 1. What can be made uniform

Take the layer $J_d$ at doubled weight $d$, linear in the label, on a prescribed region $E_d(i,N)$. Indices $i,N$ enumerate the periods and the cutoffs. The desired conclusion is a single `Renormalization` $D$ with the following [realization property](NativeDelay/Realize.lean).

$$
 \forall d\ \exists I_d\ \forall i\ge I_d\ \exists M_d(i)\
 \forall N\ge M_d(i),\quad E_d(i,N)\ \Longrightarrow\
 \forall v\text{ pure of weight }d,\quad D_{i,N}v=J_d(v)_{i,N}.
$$

Equality is simultaneous on that subspace and covers **all** derivative lists. Equivalently, it suffices to ask for equality on the finitely many slots of the original homogeneous spanning family, initially with separate onsets. This is [`slots_iff`](NativeDelay/Basis.lean). On an empty cell there is no matching requirement. For the subsequent comparison one needs release of the cells, meaning that for each fixed weight they are present at every sufficiently late period and then every sufficiently late cutoff.

Here are the necessary and sufficient hypotheses. For each $d$, at every sufficiently late period $i$ require both parts of [`FixedPeriod`](NativeDelay/Cells.lean).

* At all sufficiently late active cutoffs require the filtration for the whole layer, simultaneously for all jet lists. This part has no exceptional high jet at a late cutoff.
* For each source slot $k$, derivative list $\gamma$, ordered raw word $l$ and $\epsilon>0$, require on late active cutoffs

$$
 \left|[l] J_d(v_k)_{i,N,\gamma}\right|
 \le C_{d,i,k,\gamma,l,\epsilon}\,a_N^{b-\epsilon},
 \qquad b=-\tfrac12\big(d-2|\gamma|-\operatorname{wordWeight}(l)\big).
$$

The second cutoff onset may depend on every displayed parameter. The constant can depend arbitrarily on $i$. [`Fine.of_bound` and `Fine.constant`](NativeDelay/Scale.lean) give the exact equivalence with eventual constant one, by using half the positive exponent slack and bounding a finite prefix. Necessity follows by restricting `ren_dim` and `ren_bound`. See [`price_of_equal`](NativeDelay/Realize.lean).

For sufficiency, [enumerate](NativeDelay/Query.lean) the triples $(k,\gamma,l)$ injectively in $\mathbb N$. This keeps the order of the factors and includes the empty word. At period $i$ [delay](NativeDelay/Choice.lean) once so that $a_N\le1$, the filtration holds, and every triple of code at most $i$ passes with slack $1/(i+1)$. For each fixed triple and $\epsilon$ this suffices at every late period. At the finitely many earlier eligible periods take the maximum of their finite bounds. This proves [`delay_iff`](NativeDelay/Uniform.lean). The [finite linear span argument](NativeDelay/Span.lean) now gives the estimate for every pure label. [`WeightTurn.build`](../overlap_weight_turn_20270101/WeightTurn/Switch.lean) assembles the layers with a fixed bare lift outside the retained cells. Uniqueness concerns the formula with specified delays and lift.

There is no extraction of a subsequence to achieve the bound. The argument uses the freedom to assign early values on each layer. It does **not** prove a uniform estimate for the unmodified values at those early cells. [`geometry_iff`](NativeDelay/Symmetric.lean) includes reflection and parity covariance and exact quarter turns, by keeping the cells after the onset of the finite-lattice symmetry tests.

## 2. Fitted inputs and the original charge test

[`Panels`](NativeDelay/Panels.lean) allows different [#2840 designs](../overlap_native_bound_20270101/NativeBound/Design.lean) for different $(d,i)$. The restriction `single` keeps one specified period from a specified cutoff on. The original prices, including the initial, inverse, transport and terminal estimates for the actual histories, are applied to this restriction. All their constants, even the widths and starting indices, may therefore vary between panels. [`Checked.aligned`](NativeDelay/Tests.lean) supplies one map with exact quarter symmetry if the original same-history tests also hold eventually. The tests are required for the actual composite when a transition is composite.

For the **chosen** zero mass map, [`Verified.charge`](NativeDelay/Chosen.lean) accepts the integrated fits on the spanning slots modulo the pointwise exterior kernel, with the physical turn on the same history. Exact eventual realization on the slots and eventual physical tests imply this condition. The proof uses [`local_turn`](../overlap_native_flow_20270101/NativeFlow/Local.lean) and [the index and exterior argument](../overlap_null_twist_20270101/NullTwist/Restore.lean). Its conclusion is the original `ChargeTwo` for the ordered words. No character or continuum conclusion supplies the fits. The uniform coefficient proof can also be used without any quarter hypothesis.

## 3. Keeping the order of the limits

For two realizations with release, [`Implements.agree`](NativeDelay/Agreement.lean) gives simultaneous equality on every fixed bounded filtration at all late periods and then all late cutoffs. [`Alphabet`](NativeDelay/Words.lean) suffices for the [original lattice limit](NativeDelay/Limit.lean), [many fields, filled cells and mass comparison](NativeDelay/Alphabet.lean). The proof leaves the scalar subtractions unchanged. In particular the convergence proof uses the original intermediate box values and the original vacuum data.

If the lower cutoff of the periods must be the same $r$ at **every** weight, replace $I_d$ above by $r$, both for the data and for realization. The [fixed-period construction](NativeDelay/Period.lean) enforces the finite set of query tests also at every intermediate period $i\ge r$. The large coefficients there are covered by finite constants separately for each query. [`Audited.aligned`](NativeDelay/Synchronous.lean) also synchronizes the same-history tests without increasing $r$.

With release from $r$, two such maps agree at every $i\ge r$ for each label at all sufficiently late cutoffs. A finite alphabet gives one cutoff for all its words of arbitrary length and all test functions. This transfers [both contact bridges](NativeDelay/Bridge.lean) with their original test orders. For [reflection positivity](NativeDelay/Reflection.lean), take the finite maximum only after all reflected pairs are specified. [`Bundle`](NativeDelay/Bundle.lean) uses the existing `FixedWords.ContactN` as well as `Ordered.Contact`. [`select_pair`](NativeDelay/Apply.lean) specializes the construction and transfer at the two masses. All transfer statements require the corresponding starting estimate.

## 4. Why a separate period argument matters

Fix any protected dimension $k/2$. Compare a [bare equivariant lift](../overlap_weight_turn_20270101/WeightTurn/Bare.lean) with its restriction to doubled weights at most $i+k$ at period $i$. Both are [legal renormalizations](NativeDelay/Truncate.lean) with [all the indicated symmetries](NativeDelay/Symmetry.lean), identical on the protected subspace at **every** lattice. Every fixed finite alphabet is eventually unchanged. At each period $i$, however, the $(i+k+1)$-st power of the curvature square has weight $8(i+k+1)$ and is killed by that truncation. [Its value](NativeDelay/Powers.lean) on one radial free field is $4^{i+k+1}$ times the unit. The two raw maps disagree for that label at every cutoff. This proves failure of common-period agreement, with no claim of failure of a vacuum expectation inequality.

Given two pairs of realizations, [`two_windows`](NativeDelay/Apply.lean) chooses a common nondecreasing finite dimension at each period tending to infinity. On applying the **same** label projection to all four maps, the maps in each pair agree at every sufficiently late period from a single cutoff for the whole label space. One can preserve any fixed low dimension at every lattice and impose additional period conditions which hold eventually at each fixed dimension. In particular $k=6$ protects the raw plus label. The theorem concerns the maps. Changing labels inside the fields also requires compatible scalar subtractions and the reflection and contact estimates on the retained labels. Those estimates on the interacting history, the inputs of #2840 at individual periods, and identification of the chosen maps are still physical obligations. No statement about unconditional existence follows.

[Verification](RECEIPT.md) · [Log](VERIFIED.txt) · [Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8274101431) · [Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Construction research only. No change to scores, data conditions or open lists. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2840 instructions](../overlap_native_bound_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$BOUNDS` to its verified NativeBound output directory (no consumer build is needed). Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --bounds "$BOUNDS" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
