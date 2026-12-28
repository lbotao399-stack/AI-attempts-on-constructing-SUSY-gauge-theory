# Scope review of the cofinal energy tests for spacelike expansions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 12 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `2922d547be74e2085afd54a2f7c2c8652fb8d72e` through
[`9d1e486c5c796349a19a43101a30fae069e5096f`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9d1e486c5c796349a19a43101a30fae069e5096f),
tree `cbeaae8b4cf738904dcf5e8dc8cee06e13087b08`,
`XuGap` subtree `5ef90be69a06e43697ab51811db674ae0202ae6c`.
All feed `SurfaceGap`. The 34 distinct theorem names and axiom requests
match the supplied direct Lean logs. Only `propext`, `Classical.choice`
and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
Appendices B.2–B.3 and C.1, especially TeX lines 1608–1624,
1634–1684, 1711–1721 and 1742–1759, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [ClusterFunctional](XuGap/ClusterFunctional.lean) | `20a98da1b5f778a5844971b904e5b1547ec3d82e` |
| [ClusterOperator](XuGap/ClusterOperator.lean) | `5915056763c898e9d80442b8de322370b424fb20` |
| [CutRemainder](XuGap/CutRemainder.lean) | `63635a957ddf3f9ae79ceb640c79aa1e2490834a` |
| [LocalDamping](XuGap/LocalDamping.lean) | `ac482b983fef2a5a246362094d543516e49ea57c` |
| [OperatorCluster](XuGap/OperatorCluster.lean) | `b4c3772b326bdbd503ff868b260db050b3c687ae` |
| [RadialTable](XuGap/RadialTable.lean) | `9273c850bfb6c81ff0a43c3fb338bc64776e3edf` |
| [SurfaceCurl](XuGap/SurfaceCurl.lean) | `c6701b2c5ab0bcd0db6faf6936f7a4e397cf5dea` |
| [SurfaceGap](XuGap/SurfaceGap.lean) | `58c9cea006334cb9308cafeace61c3671163d889` |
| [SurfaceRemainders](XuGap/SurfaceRemainders.lean) | `201e1384d4e97753158023b5db13d509e4417079` |
| [SurfaceTrace](XuGap/SurfaceTrace.lean) | `975ed17e9cc60f9a2602b8d46e06bb48bbc8d7c1` |
| [UniformDamping](XuGap/UniformDamping.lean) | `d9fc24b7f9a4129e55d2725b6b58a947c4380489` |
| [WindowExpansion](XuGap/WindowExpansion.lean) | `645452237efc436fa53efbbc89ac40dd2652b98f` |

## Exact operator bound

For a coherent family $A_c$, `CoherentSlice.kernel_iff` equates the
bound $\|(1+H)^{-m}A_{1+n}(1+H)^{-m}\|\le C$ for every natural $n$
with existence of one bounded kernel of norm at most $C$ restoring
every positive real cut at the same order $m$.

One ultrafilter extending the tails works for all matrix elements.
The limits of $\langle T_n x,y\rangle$ are linear in $y$. Riesz
representation and conjugate linearity in $x$ give a linear operator
with the required bound. For each fixed cut the restored terms
eventually equal $A_c$ by coherence. Multiplication by the two fixed
bounded cut powers preserves weak matrix limits. Conversely damping
a restored cut gives a compression of the kernel. No separability,
finite rank or operator-norm convergence of these cuts is required.

## Physical application and limits

`CutRemainder` assumes a single order, constant, exponent and threshold
for all integer cuts on each fixed word and ray. Separate bounds with
cut-dependent thresholds would be insufficient. `CutRemainder.witness`
retains the order and decay. The finite list of local coefficients may
then require a higher common order. Extra damping is contractive.
The argument makes no measurability claim for an ultrafilter selection.

At $r=e^{-t}$ the same directional table gives the uncentered current
$aS+Sa$, the two basis gradients $r(dS-Sd)$ and the transverse even
primitive $r(bS-Sb+da+ad)$. The displaced labels use the half-site
velocity. The latter two words each carry exactly one radius factor.
The transverse half-site construction covers every required segment.

`MultipletChart.gap_of_surface_tests` obtains the previous sector
conclusions from these tests and the other ordered-expansion inputs.
The uniform norm inequalities and local integrability are hypotheses.
Proving them for the physical theory, realizing the covariant table,
lifts and Ward laws, and accounting for all remaining continuum inputs
are still open.

Signed 2026-12-28 04:30 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
