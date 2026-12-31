# Raw comparison words in the physical three-list integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · overlap-adjoint-20261205, adjoint overlap C17, C18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30–31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8c3c70c54bfeebd5562192053fef2f671eb1830b) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ad3619e47a2a65be16a1f903753bf93acde21757) · [Distinct same-family AI review](REVIEW.md).

## Signed reduction

Use [Rotation §4](../../overlap_occupied_rotation_dec24.md), [Regions §§2–3](../../overlap_occupied_regions_dec24.md), [Components §§3–4](../../overlap_occupied_components_dec24.md) and the [original single-mode calculation](../../../mass_gap_u04_actual_raw_and_primitive_source_20261230/notes/U13-original-Rotation-Regions-raw-comparison-antisymmetric-source-dec30.md). [Normal](Normal.lean) realizes its six cases on the occupied Wick representation. The earlier single-mode modules use Lean 4.19.0. The present proof derives the identities directly in Lean 4.32.0.

For the ordered contraction $c$ the [operator anticommutator](Letter.lean) is $(c(i,j)+c(j,i))1$. On comparison letters [PhysicalCAR](PhysicalCAR.lean) makes this the identity for opposite orientations of the same full mode and zero otherwise. A repeated adjacent orientation gives zero. An alternating triple reduces to its initial letter. Moving a distinct mode through $n$ letters contributes $(-1)^n$. For the continued contraction $d(i,j)=(c(i,j)-c(j,i))/2$ at a comparison pair,
$$
 c(i,j)-d(i,j)=\frac{c(i,j)+c(j,i)}2.
$$
Thus [either ordered opposite pair](OneMode.lean) at one mode gives its same-order continued term and a scalar $+1/2$. [Reduction](Reduction.lean) iterates through all modes. [Prefix](Prefix.lean) preserves the entire earlier prefix and all mixed contractions. [Discard](Discard.lean) justifies rejecting repeated labels inside the centered or inherited list. Supply the centered list first and the inherited list second. The `Raw` type requires the injective prefix and excludes comparison letters from it.

Under $P_+^T=P_+$, $J^T=-J$, $P_- J=J P_-$ and $P_-P_+=0$, [Source](Source.lean) and [ThreeLists](ThreeLists.lean) identify the unreduced table with the ordered matrix minus the inherited contact $P^\dagger(1-P)/2$ in the two transposed particle–hole placements. This correction vanishes when $P^\dagger=P=P^2$. Mixed pairs never change order.

## Supports before deletion

[Induced](Induced.lean) indexes the graph by positions in the supplied list. Repetitions have different positions and absent vertices cannot join components. Deleting a pair across two even factors can leave each factor odd. [Incident](Incident.lean) first stably groups the even raw comparison factors by intersections of their original supports. A shared mode requires a shared site. [Split](Split.lean) proves an exact branch-list product for disjoint mode families. [Blockwise](Blockwise.lean) retains one branch per component and the product of their scalars. [Carried](Carried.lean) preserves each component's parity and full support even on the scalar branch. Each [first representative](Representatives.lean) is least for its signed label in the reduction word. The within-component order is stable.

## Weights and integration

At input weight $h>0$, [Table](Table.lean) converts the unscaled output at $y$ with weight $h^{|y|}$ to the continued contraction divided by $h^2$ with the **surviving** input weight. Let $R$ be the analytic width parameter and put $r=\mathrm{widthCost}(s,q,1,B)/R^3$ as in [PhysicalKeys](../PhysicalKeys/README.md). For the retained-letter price $hr$, the two-letter case costs $(hr)^2+1/2$. [Cost](Cost.lean) pays every branch and multiplicity. For $d$ earlier letters and $n$ comparison letters the bound is
$$
 (hr)^d\max(1,\sqrt{(hr)^2+1/2})^n .
$$
[PhysicalProduct](PhysicalProduct.lean) recovers the original weighted coefficient at fixed field by a countable signed sum over branches and independent physical choices, using the same solved transfer. The absolute bound includes chain and residual prices and allows a separate field for each term and output. It assumes assigned paths, the stated row caps, cutoff and $h\ge R^3$.

For $R^2=l$, [Half](Half.lean) gives $r<1/2$ exactly when $4\,\mathrm{widthCost}(s,q,1,B)^2<l^3$. At $0\le r\le 1/2$, [Reserve](Reserve.lean) uses
$$
 (1+d)^j r^d \le 4^j j!\,e^{1/4}e^{-d/4}.
$$
This is a degree moment. Field differentiation requires separate estimates.

[Family](Family.lean) charges each supplied raw coefficient at its original anchor or forced hit, before deletion. [RawSum](RawSum.lean) collapses both sums on the same field. [Integrated](Integrated.lean) integrates the physical-key payloads with these branch multipliers under the original selected density. The countable sum of the integrals recovers the raw signed integral and leaves all fixed site moments and the path reserve. The assumptions include measured transfer, owner, Gaussian, geometric and original raw budget hypotheses. The original generator, common reference and history, complete selection and repair reads, connected returns, differentiated bounds and uniform physical estimates remain open. No grade change is requested.

## Reproduction

Use Lean 4.32.0 at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` built in the project's `.lake/packages/mathlib`. Supply a new private stage path.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/CanonicalBlocks
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

Standalone development checks exposed missing imports in [Zero](Zero.lean) and [Recovery](Recovery.lean). After correction a staged audit and a rebuild from an empty stage passed at trust zero with warnings fatal. Both checked 335 frozen upstream and 48 local modules. The individual and joint reports agreed on 1,847 names including 229 local, SHA-256 `854fd53dede46fc2bd84a83b21f48303a7dd8f3fc7f408f0ba1882954a1a7df3`. The kernel replay accepted 4,952 constants, found every named root and skipped 34 compiler-generated partial recursors. The admitted axiom set was `propext`, `Classical.choice` and `Quot.sound`.
