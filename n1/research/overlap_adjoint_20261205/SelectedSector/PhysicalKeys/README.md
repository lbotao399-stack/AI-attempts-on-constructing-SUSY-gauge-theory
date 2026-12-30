# Physical sends, exterior factors and the shared selected integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · overlap-adjoint-20261205, adjoint overlap C17, C18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1e8beea0ea31eb72f60605d31f6b91b29901f125) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8c3c70c54bfeebd5562192053fef2f671eb1830b) · [Distinct same-family AI review](REVIEW.md).

## Independent physical labels

In [Occupied components §4](../../overlap_occupied_components_dec24.md) the partner of a long send is a physical signed slot. [Numbered](Numbered.lean) numbers the **whole** three-list alphabet. [Receiver](Receiver.lean) restricts that choice to an injective ordered word, keeping the same path. [Atlas](Atlas.lean) assigns chains before the other letters are chosen. A send outside the word has zero open entry, zero contraction row and zero column. The [signed table](ZeroTable.lean) therefore vanishes. Its charge still enters the price.

[Independent](Independent.lean) takes the countable support of each single-letter charge. The product sum recovers the ordered Wick coefficient, including signs and multiplicities. Short classes remain grouped and class zero can receive a long send. The Wick recursion enforces compatibility.

## Disjoint components

Keep the original order within each component. For disjoint decorated supports [Separated](Separated.lean) proves both cross-contraction zeros and excludes a common nonzero exterior output. [Exchange](Exchange.lean) proves graded exchange inside a longer word. [NoRepeat](NoRepeat.lean) localizes duplicate-key rejection. For even reduced blocks exhausting the word, [Assembly](Assembly.lean) gives
$$
\sum_{\substack{\tau\\\mathrm{individual\ choices}}}
  [y]\prod_{\substack{t\\\mathrm{ordered\ components}}}
  \mathrm{reduced}(t,\tau)
  =\mathrm{wordRead}(y).
$$
Here $[y]$ extracts the exterior coefficient at the ordered output $y$. [Intersection](Intersection.lean) takes connectivity on the full vertex type. To obtain exactly the displayed graph, use a list exhausting that type. An omitted vertex can join displayed groups.

[LocalState](LocalState.lean) permits different field arguments agreeing with the common field on the corresponding read sets. The gauge integral still uses one field. [Paid](Paid.lean) bounds the sum of absolute output coefficients, including cover and residual-length prices, by the product of the individual vertex prices. For a word of length $n$, $r>0$, $h\ge r^3$ and cutoff $k$ satisfying $r^2e^{-(k+1)/2}\le1$, [LocalPrices](LocalPrices.lean) bounds the sum of those prices by
$$
\left(\frac{\mathrm{widthCost}}{r^3}\right)^n.
$$

## Integrated application

[Physical](Physical.lean) uses the solved rectangular transfer, measured paths, owner and Gaussian data, and [the same-field regular and forced budgets](../OccupiedCover/README.md). Under the displayed radius and locality hypotheses and $\mathrm{widthCost}\le r^3$, the roster is countable. Each original-density term is integrable. The sum of its integrals gives the original signed integral at every exterior output, with the prescribed-site estimate for all fixed moments and a quarter exponent in reserve. This application uses the independent labels directly. The exterior product identity and separate-output bounds are additional results. Put $r^2=l$ to identify the analytic width with the geometric block size.

The input still requires actual reduced words. The raw reduction, generated owners, selection and repair reads, connected returns, differentiated estimates and common physical history remain open here. A strict half gain needs a stronger width inequality. No score change is requested.

## Reproduction

Use Lean 4.32.0 at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` built in the project's `.lake/packages/mathlib`. Supply a new private stage.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PhysicalKeys
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The first standalone builds exposed missing namespace qualifications in [Reindex](Reindex.lean) and [Exchange](Exchange.lean). After correction the staged audit and a separate rebuild from an empty stage passed at trust zero with fatal warnings. Both checked 324 pinned and 30 local modules, 4,610 replayed constants and 1,673 named roots including 143 local. The kernel skipped 31 generated partial recursors. The individual and joint reports agreed, SHA-256 `374f2c453f8d86f7a1db073e87b45fddf833177d9eb80b3555b21fc65216f9b2`. The admitted axiom set was `propext`, `Classical.choice` and `Quot.sound`.
