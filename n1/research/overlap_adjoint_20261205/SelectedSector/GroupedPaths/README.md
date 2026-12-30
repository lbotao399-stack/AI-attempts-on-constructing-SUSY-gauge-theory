# Lifted products and a selected occupied integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [draft PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · overlap-adjoint-20261205 · adjoint overlap C17, C18 · U1.U03 and U1.U04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bda7ea8b776786ac8ea654d938eb7bdda11b9c3a) · [Lean proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/546580d2775ef21dafd634b934e7142e15d066cb) · [analytic proof](CurvedTransfer.md) · [scope reviews](REVIEW.md).

## 1. Lean 4.32

For the two integer displacements $z,w$ in one product, [sorting](RouteArea.lean) interchanges axes in the second walk with later axes in the first and cancels backtracking. It makes
$$
 \sum_{\substack{1\le\mu<\nu\le4\\\mathrm{axis\ pairs}}}
       |z_\nu||w_\mu|\le |z|_1|w|_1
$$
crossings. For a fundamental plaquette cap $\delta$, the [adjoint defect](RouteDefect.lean) costs at most $2\delta |z|_1 |w|_1$ per fixed exterior color pair. The contraction of the intermediate color precedes the bound. The spin signs agree on the same lift. The [integer convolution](LiftComposition.lean) includes all windings. For the scalar absolute first moments $a,b$ of the two tables, the [two matrix sums](LiftRows.lean) cost at most $6\delta ab$, including the last three colors. [ReadRoutes](ReadRoutes.lean) records the links inspected by a direct lift or a product difference. Its length bound includes the direct comparison path.

Use [FreeCompression and PairErrors](NativeCompression.lean), the [free columns](NativeColumn.lean), the [free ends](NativeEnds.lean) and $t\ge1$ with $0\le\delta t^{18}\le1/64$ and $\delta\ge0$. The [projected inverse](NativeTransfer.lean) has both sums bounded by $4t^5$. For the direct end budgets $e,r$ at the fine and coarse roots respectively, [EndBounds](EndIdentities.lean) gives
$$
  \begin{aligned}
  \|BKA_F\|&\le 2t^5,&\quad\|1-BKA_F\|&\le3t^5,\\
  \|Y\|&\le39\delta t^{16},&
  \text{end budgets}&\le(e+40\delta t^{16},r+40\delta t^{16}).
  \end{aligned}
$$
Here a norm bounds both sums of the stipulated absolute expansions. A generic `Admits` hypothesis alone does not certify link dependence or geometric locality.

For an injective list of $n$ signed slots, let $s,b$ bound the open and pair rows, with $s\ge0,b>0$, and $h>0$ weight each exterior letter. The [complete sum](CompleteWord.lean) uses disjoint matching targets. The [least positive budget](OptimalRow.lean) solves
$$
 s+\frac{b}{h^2 r}=r,\qquad
 r=\frac{s+\sqrt{s^2+4b/h^2}}{2}.
$$
Here $r$ denotes the per-letter budget. The unscaled weighted sum over the whole exterior basis is at most $(hr)^n$. The [physical specialization](TransferWord.lean) keeps the incoming, comparison and physical argument rows and the [ordered contractions](ContinuedPair.lean).

[IntegratedNative](IntegratedNative.lean) requires the physical error, chart, [width and coefficient](WidthTransfer.lean), [realized owner](RealizedOwners.lean), [Gaussian](SelectedGaussian.lean) and measurability conditions displayed there. It proves summability of the signed family on the selected chart and integrability of the clipped coefficients against the same density. The integral of absolute values summed over exterior outputs and the sum of the norms of their integrals are both bounded by `integralPrice` with one `ownerProduct` times the input family bound $B_0$. This is one selected component. The joint regular and forced induction for the original law remains open.

## 2. Analytic one-pair bound

[CurvedTransfer](CurvedTransfer.md) uses the physical color-scalar free symbols, the original spin signs and a real constant wave multiplier. For width $L$, fine plaquette cap $\delta$, straight-transport and wave discrepancies bounded in sum by $\varepsilon$, and the incoming graph multiplier $B$, it suffices that
$$
 0<a\le c_0/L,\qquad L^2\delta+\varepsilon+L\|B-1\|_a\le c_1 .
$$
Here $a$ is the length rate. The proof gives an inverse of operator norm at most $CL$, the two end sums $CL^{-3/2},CL^{5/2}$ and the logarithm of the original positive scalar with the rank correction in (11). This wider range is outside the formal proof above.

## 3. Reproduction

Use a clone with the input objects, native Lean 4.32.0 at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and a populated Mathlib project at `81a5d257c8e410db227a6665ed08f64fea08e997`. Supply the executable and project directory containing `.lake/packages/mathlib`. The output directory must be new and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/GroupedPaths
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The [driver](verify.py) checks [96 upstream modules](sources.tsv), 92 local modules and the import closure, then compiles with `-j1 --trust=0 -DwarningAsError=true`. [Kernel replay](kernel.lean.in) imports the library base separately and checks that every queried root is present in the replayed environment.

On 30 December 2026 UTC the author first audited the separately built modules, then built all 188 project modules again in an empty stage. In each run the 949 individual and joint queries (465 local) agreed, with report SHA-256 `b5f9240b1b4651301907ce4fedbc6871edfdba6f9bf841e889a5910af854885c`. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Replay accepted 3,350 constants and found all 949 roots. The 29 skipped declarations were partial compiler helpers ending in `._unsafe_rec`, including those of `orderedAxes`, `crossings` and `Paths.power` locally. None was an unsafe declaration. The [distinct reviewer](REVIEW.md) inspected the earlier staged evidence.

[Signed words](../SignedRows/SignedWords.md) gives a separate analytic estimate for the internal square sums and the length grouping at the wider cap.
