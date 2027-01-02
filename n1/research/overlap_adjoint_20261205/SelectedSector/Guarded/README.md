# Principal and companion terms on one physical chart

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c740994e3ddf320ec4971e7b9bfc9f6bead8f7b5) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/75d2816cb2918862d06c1e5406e9ee3d7b23e958) · [Internal same-family AI review](REVIEW.md).

## Linear selection

Use [Components §§3–4](../../overlap_occupied_components_dec24.md) and [November pp. 140–142, 156](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The [record](Record.lean) contains the complete query and an ordered list of represented links. Its raw tensor includes the indicator and the hard protectors. A failed test leaves that tensor alone and [identifies an incident obstruction](Incidence.lean).

At a remote occurrence write $\chi_{\rm int}$ for the product of its interior profiles. Taking $R$ to be the source threshold on p. 141, [smooth even profiles](Radial.lean) use squared vector lengths, equal one through $2R$ and vanish from $8R$. For the rare profile use $R$ and $R_1$ with $R<R_1<2R$. On the active interior assume the indicator and protectors are one and the raw and smooth readings agree. Then the [whole-tensor identity](Tensor.lean) gives
$$
 h_{\rm pr}=\chi_{\rm int} h_{\rm smooth}=\chi_{\rm int}h_{\rm raw},
 \qquad h_{\rm co}=h_{\rm raw}-h_{\rm pr}.
$$
By the [plateaus](Plateaus.lean), the product of all rare profiles times $1-\chi_{\rm int}$ vanishes. At the successive list positions the [companion weights](Partition.lean) are
$$
 (1-\chi_{\rm int})(1-\chi_{{\rm rare},i})
 \prod_{\substack{j<i\\\mathrm{guard\ positions}}}\chi_{{\rm rare},j}.
$$
Together with the principal these are nonnegative and sum to one. [BeforeWick](BeforeWick.lean) moves the selection onto the whole tensor before any real-linear component evaluation, under the protected-value and plateau identities. The joint ordered table, every cross pair and the original $1/n!$ remain unchanged. The procedure applies to each occurrence of the expanded inherited exponential.

[Queries](Queries.lean) uses the union of the old fine support and the two chains at every slot. Permutations preserving the sites and chains with the same old support give the same record. For output radius $b$ use the represented $Mb$ window. Both ends of path links with stencils of radius $Hb$ fit for $M=H+1$ by [Stencil](Stencil.lean). The query retains a further [$600b$ protection](Window.lean). Every non-tree link in the supplied embedding with initial site projecting into the window is listed once per record. [Location](Location.lean) recovers a fine link from the coarse cell, the four remainders modulo $l$ and the direction for any translated origin. There are $4l^4$ possibilities per cell.

## One Gaussian event per physical edge

[Selections](Selections.lean) gives equality of both the signed sum and the total absolute sum at each field. Group choices by the [set](Fibers.lean) $U$ of distinct representatives outside the already selected `pre`. Each group has mass at most one. On its support all $|Z_j|^2\ge R^2$ for $j\in U$. Shared representatives give an intersection of queries. With fixed records and a continuous held argument, [local vanishing](DerivativeSupport.lean) gives the same support implication for every nonzero iterated derivative. Differentiability and derivative sizes are separate questions.

[Restrict](SameChart.lean) the chart to the simultaneous event without changing the density or the owner values. The restricted [price](Price.lean) uses `pre` union $U$. The extra factor after multiplying by $e^{\mu |U|}$ is
$$
 q^{|U|},\qquad
 q=\exp\left(\mu+\frac{2a_c K_c|\chi|-a_c R^2}{4}\right),
$$
where $\chi$ indexes the vector coordinates of one edge, and $a_c,K_c$ are the Gaussian tilt and covariance bound. For $N$ possible new edges in a word with full union $A$, [subset summation](SubsetSum.lean) and [counting](ReadCount.lean) give
$$
 \sum_{\substack{U\subseteq\mathrm{guards}\setminus\mathrm{pre}\\\mathrm{distinct\ edge\ sets}}}
 q^{|U|}
 =(1+q)^N\le e^{qN}\le e^{n_b(A)}
 \quad\text{if}\quad q(2b+1)^4\,4l^4\le1.
$$
This spends one cover unit. [OneOrder](OneOrder.lean) restores the retained path reserve exactly. The [connected estimate](../ConnectedGas/README.md) spends a second unit.

## Physical application

[`guarded_gas`](Physical.lean) uses the solved transfer, one path assignment and the [original signed exterior read](PhysicalRead.lean). [Reading](Reading.lean) includes the empty term, scalar vertices, output $h$-weight and the joined density. Its signed sum of integrals equals the integral of the original coefficientwise series. [AllChoices](AllChoices.lean) uses a volume-dependent price only for the unrestricted equality.

For a fixed moment $j$ put
$$
 R'=\mathrm{hitCost}\ l\ b\ (M+600)\ j\ (\delta+2)\ (\eta_r+\eta_f),
 \qquad V_b=(2b+1)^4.
$$
At one site, test connected words with at least $i+1$ occurrences and at least $k_0$ distinct new representatives. The [bound](TwoTails.lean) on their absolute integrated readings with union exponent $\delta$, span moment $j$ and retained path reserve is
$$
 e^{-\mu k_0}\,\mathrm{integralPrice}
 \left(\mathrm{ownerProduct}\cdot R'(V_bR')^i\right)
$$
with the original remaining arguments and `pre`. It requires $V_bR'\le1$ and $\mu\ge0$. The two factors decay for $V_bR'<1$ and $\mu>0$ respectively.

The [regular anchor and forced hit envelopes](Envelope.lean) bound the $h$-weighted coefficients uniformly on the chart before selection. Other hypotheses include the fitted geometry, inverse and width estimates, physical links and Gaussian embedding, realized owners and measurable data. Completeness of these inputs, matching tensor records, the actual protected kernels, the short lifted hull and the identification of blocked sets with compulsory owners still require proofs. Forced prices here apply to the inherited exponent. Disjoint exceptional lists, derivative estimates, the logarithm and generation on the full common history remain open. No grade change.

## Verification

Pinned Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Supply an absent stage path outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/Guarded
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The individual development builds, staged audit and independent empty-stage rebuild passed at trust zero with warnings fatal. Both kernel passes replayed 401 frozen and 43 local modules, 5,120 constants and 2,000 named roots including 138 local. They skipped 31 generated partial recursors. Individual and joint reports agreed, SHA-256 `28613c3e65c667ffe3bd164d1782ef6c4313c03d4eec118e32025534775e6948`. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
