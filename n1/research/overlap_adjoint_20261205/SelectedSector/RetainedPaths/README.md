# Retained long paths in the signed occupied integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · overlap-adjoint-20261205, adjoint overlap C17, C18, U1.U03 and U1.U04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3910d986931539bc9ea4bc5a33de6fe415c0ae70) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0077499ad7c631a4ffa16112245d94e13de3c84f).

[Independent scope check](REVIEW.md) by a distinct same-family AI reviewer.

## What is summed

[PhysicalExpansion](PhysicalExpansion.lean) applies [SignedWords §3](../SignedRows/SignedWords.md) to the physical creation, removal and comparison arguments. It gives the width dependence of (7) with the explicit constant below, using one label per occurrence. The [two directions](BothRows.lean) use a common projected inverse on one selected chart. The proof requires the displayed scaled inputs, weighted defect, argument bounds, local measurable paths and exact complement identity. The existence of those inputs for the full history is open.

For the [length cut](LengthSplit.lean) at integer $k+1$, a path with length $d$ and rate $\alpha$ is short when $\lfloor\alpha d\rfloor\le k$. [SlotLabels](SlotLabels.lean) keeps a short class $j$ on an open or the same $j$ on both ends of a contraction. A long open stores the actual output and path. A long send stores the receiving occurrence and path, with class zero at its receiver. The table still sums the original signed matchings. A receiver used in another pair cannot contribute to that send. [ResolutionLimit](ResolutionLimit.lean) proves equality coefficient by coefficient using finite boxes and a summable bound. This includes the empty word.

At one occurrence let $s$ bound the open first sum, $q^2$ the contraction square sum and $B$ its first sum. All three are for the positive path prices at rate $\alpha$. For exterior weight $h>0$, [Rescaled](Rescaled.lean) multiplies a short letter by $e^{j/2}$ and a long letter by $1/\varepsilon$. The product of slot factors cancels by multilinearity. A long open with bound $p$ has remaining price $\varepsilon+hp$. For a long send with bound $p$ it is $\varepsilon+p$ since $\sqrt{\varepsilon^2+p^2}\le\varepsilon+p$. The [limit](FixedRead.lean) is taken at fixed labels before summation. The short price is $e^{-j/2}\sqrt{1+q^2}(1+hs)$.

For cover exponent $\chi\ge0$ pay $e^{\chi+j/4}$ on a short slot and $e^{2\chi+\alpha d/2}$ on a long slot. With $\alpha$ times the positive integer cover radius at least $\max(k+1,8\chi)$, [TwoChains](TwoChains.lean) and [WordCover](WordCover.lean) pay the actual chain sizes and leave $j/4$ or $\alpha d/4$ in the exponent. Every inspected link and every nonzero target of that row lies on this common cover. Disjoint covers exclude a pair and a shared open output. [ReadCosts](ReadCosts.lean) keeps any separate dependence of the input coefficient explicit.

## Scale dependence

The [slot cost](OneSlot.lean) in input units is at most
$$
\frac{e^\chi\sqrt{1+q^2}(1+hs)}{h(1-e^{-1/4})}
+\frac{e^{2\chi-(k+1)/2}}{h}(B+hs).
$$
Use $R=\sqrt L\ge1$ for the blocking width $L$. With the open and pair factors $s_0,B_0$ of [BothRows](BothRows.lean), take $s=s_0/R^3$, $B=B_0R^2$, $h\ge R^3$ and $k=\lceil2\log(R^2)\rceil$. Since $R^2e^{-(k+1)/2}\le1$, [ActualWidth](ActualWidth.lean) gives
$$
\frac{1}{R^3}\left(
\frac{e^\chi\sqrt{1+q^2}(1+s_0)}{1-e^{-1/4}}+e^{2\chi}(B_0+s_0)\right).
$$
[CompleteCost](CompleteCost.lean) sums the suprema over fields separately for each output and label. It selects one countable support for every field, even if ambient path types are uncountable. [KeyCost](KeyCost.lean) uses injectivity of the signed occurrence list.

[OriginalTable](OriginalTable.lean) recovers the original physical family from these terms. [IntegratedItems](IntegratedItems.lean) commutes the signed sum with the selected integral and bounds the sum of the absolute integrals with their cover prices. The physical input bound is the finite sum of absolute input coefficients times the displayed factor to the degree, uniformly on the same chart. The conclusion uses the same complex density and owner product. The owner, ratio and score hypotheses are those of the [selected Gaussian](../GroupedPaths/SelectedGaussian.lean).

This is one measured component. The full coefficient induction still needs the incoming price, the original compulsory and optional reads, all differentiated regular terms, forced terms and the connected returns on the same history. No grade change is claimed.

## Verification

Use Lean 4.32.0 at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and a project with Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` built in `.lake/packages/mathlib`. Use a fresh stage outside the clone.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RetainedPaths
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The first separate import of IntegratedItems lacked the RetainedPaths prefix. The corrected source passed individual builds. An audit of the author's staged objects and a full rebuild in an empty stage both checked 262 pinned and 37 new modules. Both runs used one Lean thread with trust zero and warnings as errors. Individual and joint reports agreed on 1,414 names including 153 local names, SHA-256 `55ea5ed0bb9283c562fa713879178d5340ad2a5b7fbc7d084a8da7f5975593ce`. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. The kernel replay over the library base accepted 4,225 constants and found all 1,414 roots, skipping 30 generated partial recursors.
