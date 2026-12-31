# The inherited exterior exponential on one selected chart

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · overlap-adjoint-20261205, adjoint overlap C17, C18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ad3619e47a2a65be16a1f903753bf93acde21757) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c740994e3ddf320ec4971e7b9bfc9f6bead8f7b5) · [Distinct same-family AI review](REVIEW.md).

## Ordered occurrences

In [Regions §3 (5)](../../overlap_occupied_regions_dec24.md), let $A_i$ be a decorated support, $p_i\ge0$ its independent price and $R'$ the per-site bound with one spare cover unit. Use the minimum connected ball count $n_b$ of [November p. 44](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). On every finite selection the hypothesis is
$$
  \sum_{\substack{i:\ z\in A_i\\\mathrm{selected\ labels}}}
             p_i e^{n_b(A_i)}\le R'.
$$
[Sites](Sites.lean) takes intersections on positions in the word. For a finite root set $S$, write $F_N(S)$ for the [sum through order $N$](Truncate.lean) including the empty word, with each component meeting $S$. Each word of length $n$ has divisor $n!$. For $z\in S$, [delete](Delete.lean) one marked hit of $z$. Each remaining component meets $S\setminus\{z\}$ or the removed support. In the upper bound marking any such hit is allowed. The [reinsertion sum](Factorial.lean) at order $n+1$ supplies $(n+1)/(n+1)!=1/n!$, also with repeated labels. Thus
$$
 F_{N+1}(S)\le F_{N+1}(S\setminus\{z\})+
 \sum_{\substack{i:\ z\in A_i\\\mathrm{vertex\ labels}}}
 p_i F_N((S\setminus\{z\})\cup A_i).
$$
With $V_b=(2b+1)^4$ one has $|A_i|\le V_b n_b(A_i)$. Under $V_bR'\le1$, the recurrence applied to prices $p_i/(V_bR')$ gives
$$
 F_N(S)\le e^{|S|/V_b},
 \qquad F_N(\{z\})-1\le 1/V_b,
 \qquad 1+1/V_b\le e^{1/V_b}.
$$
[Forest](Forest.lean) and [Point](Point.lean) prove these estimates. [Tilting back](Tail.lean), [exhaustion](Absolute.lean) and [Torus](Torus.lean) give, including $R'=0$ separately,
$$
 \sum_{\substack{n\ge m+1\\\mathrm{orders}}}\frac1{n!}
 \sum_{\substack{u:\{1,\ldots,n\}\to I\\
        \mathrm{connected},\ z\in\bigcup_i A_{u(i)}}}
 \prod_{\substack{1\le i\le n\\\mathrm{positions}}}p_{u(i)}
 \le R'(V_bR')^m .
$$
The bound decays geometrically for $V_bR'<1$. It improves (5) throughout its domain. A connected word [joins its minimizing covers](Region.lean). Its total span is the sum of the old cover counts and of both assigned chain sizes with multiplicity. [Moment](Moment.lean) retains the union exponent $\delta$ and the $j$-th power of one plus that span using input exponent $\delta+1$.

## Signed equality

[Components §3](../../overlap_occupied_components_dec24.md) expands the incoming exterior exponential. At each position choose a monomial and its physical open, send or acceptance data. [Joint](Joint.lean) evaluates the concatenation in **one** ordered Wick table. Cross-occurrence pairs keep their signs. The product estimate applies to the absolute majorant.

[Positions](Positions.lean) and [Packing](Packing.lean) enumerate the ordered slots and identify the two ways of choosing all path labels. For distinct incoming keys [Restore](Restore.lean) sums the joint coefficient. [OneList](OneList.lean) represents the input exterior algebra by Wick operators on the full alphabet. [Observe](Observe.lean) preserves the surrounding lists. Within the inherited list [skewness](Inherited.lean) holds even off cap, so a repeated key there gives zero. No antisymmetry between different lists is assumed.

For $d_i$ incoming slots at occurrence $i$, multiply the original coefficient by $h^{d_i}$ and divide each contraction by $h^2$. The [result](Original.lean) at output $y$ is exactly $h^{|y|}$ times the unscaled reading. [Powers](Powers.lean) keeps the noncommuting order. [Equality](Equality.lean) includes scalar vertices and order zero. [RawSeries](RawSeries.lean) recovers the coefficientwise series of the physical read of $E^n/n!$ for a finite inherited polynomial $E$. The [unrestricted absolute sum](Aggregate.lean) is bounded by the exponential of the **volume-dependent** input price, sufficient for rearrangement at fixed volume.

## Selected integral

[Physical](Physical.lean) solves the common transfer under the listed inverse, defect, local path, argument and width conditions. [PhysicalSeries](PhysicalSeries.lean) gives integrability and a signed sum of integrals equal to the original series integral under the joined density. For each fixed $j$ use
$$
 R'=\mathrm{hitCost}\ l\ b_0\ M\ j\ (\delta+1)\ (\eta_r+\eta_f).
$$
[Selected](Selected.lean) puts $R'(V_{b_0}R')^m$ and one owner product into the [Gaussian estimate](../GroupedPaths/SelectedGaussian.lean). This pays the sum of absolute integrated readings of the tested subseries, with union weight, total span moment and path reserve. It requires $V_{b_0}R'\le1$ at that $j$. The support intersection graph is evaluated before summing decorations.

The theorem assumes the old $h$-weighted regular and forced budgets, owner and Gaussian data, measurability, complete support and geometry hypotheses. The forced classification here supplies a price for the inherited exponent. The disjoint exceptional list, actual seed and coefficient generation, linear principal and companion split, mixed raw comparisons, gauge independence, connected logarithm and differentiated common history still require proofs. No grade change is requested.

## Reproduction

Use Lean 4.32.0 at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` in the project's `.lake/packages/mathlib`. Supply a new private stage path.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ConnectedGas
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The individual development builds, staged audit and separate rebuild from an empty stage passed at trust zero with warnings fatal. Both full passes checked 356 frozen and 46 local modules, 4,883 constants and 1,863 named roots including 176 local. The kernel skipped 31 compiler-generated partial recursors. The individual and joint reports agreed, SHA-256 `96efb0a60ebee7b6a5012a56e2047b7e16f51df8b30aa99444ba288fd9c848a0`. The admitted axiom set was `propext`, `Classical.choice` and `Quot.sound`.
