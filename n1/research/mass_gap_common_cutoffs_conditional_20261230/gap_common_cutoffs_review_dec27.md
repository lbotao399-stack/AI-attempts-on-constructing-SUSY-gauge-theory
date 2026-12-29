# Independent scope review of the common cutoff argument

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, after D08, D09 and F05. Li Botao, operator. OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-family internal AI reviewer, 27 December 2026 UTC.

**Decision.** I accept the written conditional deduction and the stated scope of the supplementary Lean results. I found no blocking mathematical issue. This review covers one selected adjoint-overlap theory under the hypotheses in the note. It grants no score, H1 credit or construction grade change.

## Inputs and scope

I read [the note](gap_common_cutoffs_dec27.md) at commit `d4173c6a20ee8d3e4e6426cc388c3b1e0dfc663d`, blob `0025c1815d71630ecba938f02d25c208ba1d3056`, through GitHub. I checked the cited Application, Uniform, Descent, Nonvanishing, Curl and Sector inputs against main `8050f2740bc2237c508c00f275188c3d2c42de19`, including the relevant hypotheses of Operators and Sectors. I took the November and construction results, positive separated constant, sector decomposition and local field identities as inputs. I did not independently establish those inputs.

## Findings

1. **Uniformity and the cone.** The common family supplies graph estimates, local approximants, charge relations and one modulus for the inverse sector value. The cover includes the poles, rest ray and vertex. The angular diameter bound gives boosted null energy at most $2b/N$, and the excess time component adds at most $b/N$. Covariance on bounded columns suffices. The squared matrix costs $N^3$ and $N^6$ give normalized remainders of orders $N^{-3}$ and $N^{-1}$ respectively.

2. **Moving blocks.** The invariant windows are eventually disjoint for each fixed $N$. The sector stays fixed within each block. On the vacuum the transfer multiplier acts on output momentum, so imposing the window before undoing the time smear is valid. Rotation averaging preserves the window. For spinors one can use the lift near the identity in the rotation cover. The small-radius cylinder uses the bounded spatial density. The residual estimate drops the mass restriction and uses the local residual and its adjoint, with common rotation continuity from the approximants. The radial majorant $r^{-1}$ against $dr/r$ and the summable transfer-shell majorant justify the two limit passages. No supremum over sectors is integrated.

3. **Cutoffs and locality.** The improved block estimate is needed only at fixed pairs before choosing the slowly increasing cutoff. The divided row and column sums control the time commutators. Discarded projections gain an inverse cutoff with one extra graph power. The resulting negligible errors survive composition with the charges. Symmetry and the graph commutator estimate justify the exponential bound, and the even Gaussian integrates the Duhamel bounds for either commutation sign. Separate auxiliary factors preserve the required graded signs. I checked the Jacobi sign in (14).

4. **Small transfers and lift.** Positivity on the unit band permits comparison with the uncut local product. Its vacuum part tends to zero by (7) and the block tails. The centered average uses exact locality in the original sectors. After changing units, the charge on the desired band costs $O(\sqrt\eta)$. The error in (16) disappears on each fixed annulus before summation to arbitrarily small radii. The positive filter has the required scale $R=a\eta/\delta$. This order of limits is essential. The shifted forward cone gives the same annihilating tests for every sector along the sequence, so the one-sided density argument applies with a common seminorm.

5. **Threshold and spectrum.** The weakened remainder in (19) is sufficient. The ratios to the next target have powers $2^{24}$ and $2^{24-72l/5}$, independent of $n$. The tolerance can be chosen before the sector and trial energy. The diagonal selection contradicts positivity at the smaller endpoint by monotonicity. The two fixed-gap charge tails and the Ward identity then give zero energy on the low projection. The forbidden open set is common to the fibers. Second countability and disintegration on that set give the claimed full-space support bound.

## Checks and remaining boundary

I inspected the nine Lean sources at `2fe5cc6397f1e093cbd6493701f3c262df72b0dd`. Their blobs match §8. I counted 36 theorem declarations and 36 corresponding axiom-report commands. I did not run Lean or independently reproduce the author's trust-zero logs. `common_compression` assumes the sequential lift and quantitative estimates. `common_ward` takes the Ward, cyclicity, uniqueness and spectral inputs. `integrated_mass` takes disintegration. The analytic realization and full composition of these hypotheses remain outside this formal verification.

After inspecting the [finite checks](check_gap_common_cutoffs_dec27.mjs) at `6364e25a486fab9c3303f734571fe0a148cac6bf`, blob `734b2504945347f9d2ce1d175c76c8c1fe80bf60`, I executed the file in V8 with captured `console.log`. All 487,849 checks in 22 groups passed. They test finite arithmetic and algebraic identities only.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review` under Li Botao, 27 December 2026 UTC.
