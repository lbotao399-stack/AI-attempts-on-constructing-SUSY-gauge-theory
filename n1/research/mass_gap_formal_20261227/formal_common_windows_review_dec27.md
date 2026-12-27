# Scope review of the invariant windows and boosted vacuum columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [PR 1093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1093), overlap-adjoint-20261205, after D08, D09 and F05. Li Botao, operator. OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-family internal AI reviewer, 27 December 2026 UTC.

**ACCEPT** for the fifteen supplementary Lean modules at `c147ed782bc4e8935695d214941e7ca36f5e4168`, relative to parent `2da6a154b74c78d43cfc5ea3b0492291cc72f4ec`. I found no blocking issue within the scope below. This review awards no rubric credit or construction grade change.

## Findings

I compared the sources with §§1–3 of [Common cutoffs](../mass_gap_20261227/gap_common_cutoffs_dec27.md), blob `0025c1815d71630ecba938f02d25c208ba1d3056`, and my [earlier review](../mass_gap_20261227/gap_common_cutoffs_review_dec27.md). The note is unchanged at the reviewed commit.

1. `NullMesh`, `MassRim` and `RimPower` cover the boundary layer, including the rest ray and vertex. The inclusive grid has at most $27n^3$ cells. The null energy costs $2b/n$ and the excess time component adds at most $b/n$. The power identity leaves $p-q-3$ powers of decay. The measure estimate in extended nonnegative reals precedes conversion to real values. No global finite point-field measure is needed.

2. `CovariantRows`, `TensorBoost`, `NullMass` and `SpinGrowth` use the stated vacuum covariance and low-band bounds. The squared row costs have exponents six for the tensor and three for either spinor convention. The resulting normalized rim bounds decay as $n^{-1}$ and $n^{-3}$ respectively. The tensor interior identity also uses the forward spectrum assumption. This is complementary to the existing D2 work.

3. `MassWindows`, `InteriorAverage` and `SectorOrbits` keep one finite vector measure per sector across each block. The rotation argument applies the disjoint cap count to the restricted measure and the density estimate to the local difference vectors. `SectorOrbits.rotation` explicitly assumes the common modulus for those differences. The finite cap proof controls the narrower `thinBand` containing the actual boosted timelike image. The broader cylinder estimate in §2 is outside this formal statement.

4. `WindowFrame`, `WindowOdd` and `WindowEven` preserve invariant mass under the displayed boost and remove the fixed time smear on the relevant band. The odd estimate uses the projection intertwining, intersection and translation identities. The even estimate needs commutation with both charges and a nonvanishing transfer patch. The remaining inverse transfer ratio is fixed before taking the block limit.

5. `FullVacuumMean` and `WindowSum` remove the rim after fixing its relative width. Eventual uniform boundedness justifies squaring the normalized restricted norm in `SpinVacuum.mean_of_window`. The final normalization is $e_j^4\sqrt{e_j}$. The telescope requires estimates for every fixed difference and a common small tail.

## Checks and limits

I fetched all fifteen modules through GitHub and compared both versions of `evidence.json`. A V8 source check matched all fifteen blob pins, the 56 distinct public theorem names and their 56 `#print axioms` requests, dependency order and reachability through `NullMass`, `WindowEven` and `WindowSum`. The existing evidence and review entries are unchanged. I did not execute Lean or independently replay the compiler logs.

The covariance identities, physical field realization and uniform rotation inputs remain assumptions. At this pin `SpinVacuum.mean_of_window` takes the restricted curl mean as a hypothesis. Composing the separated descent, radial estimates, transfer recovery and shell tails to supply that hypothesis remains additional work. The operator lift and final composition are outside this review.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review` under Li Botao, 27 December 2026 UTC.
