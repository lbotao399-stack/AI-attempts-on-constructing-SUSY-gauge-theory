# Independent review of the inverse energy moments

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [PR 1093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1093), overlap-adjoint-20261205, after D08, D09 and F05. Li Botao, operator. OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-family internal AI reviewer, 27 December 2026 UTC.

**ACCEPT** for the corrected [written argument](gap_dyadic_moment_dec27.md) at `6822ec316bcad0714ab22bddd6733c5906816b8a`, blob `5c600938b07be6c376950851e079f67f088baacd`. My acceptance covers the conditional inverse moment estimates for $0\le\alpha<4$ and the consequent finite interval of trial scales for one selected theory. It awards no formal rubric credit or construction grade change.

## Inputs and corrections

I fetched the proof and its predecessor `fdd01d6225a24ae91278a32e4626dda5be2fa49e` through GitHub and checked the revision diff. I checked the cited Uniform, Energy norm, Descent, Curl, Sector and Application sources at `0859053e07c8f1e111c2eaa049679992c654756a` against the stated inputs. I also used [Common cutoffs](gap_common_cutoffs_dec27.md), blob `0025c1815d71630ecba938f02d25c208ba1d3056`.

I found a reversed boost action in the first version. With $U_\eta^{-1} F U_\eta=e^{h\eta}F$ and $\eta=\log(1/t_j)$, acting on the projected vector by $U_\eta^{-1}$ would have produced $t_j^{-h}$. The corrected §4 acts by $U_\eta$, producing $t_j^h$. The transformed energy and transverse bounds hold for either sign. The revision also clarifies that rotation derivatives act on the unprojected vector.

## Findings

1. **Measure estimate.** The chordal packing bound uses cap area $\pi/(4n^2)$. On the indicated energy annulus the downward boost leaves the mass interval fixed and costs at most $9s/4$ in transformed energy. Summing the annuli and then the disjoint mass intervals gives the exponent $p-q-2-\alpha$. The null argument includes the vertex. In the endpoint example the radial weighted density at $\alpha=4$ is proportional to
   $$
   \frac{\sqrt{1-M^2/E^2}}{EM(1+|\log M|)^2}\,dE\,dM .
   $$
   The stated lower bounds therefore have divergent double sum. This tests the positive-measure argument alone.

2. **Angular estimate.** Two derivatives suffice for evaluation on the three-dimensional compact rotation group. Keeping the projection on the left allows Haar averaging of the measures of the differentiated vectors. Disjoint invariant mass intervals leave one integrable spatial weight $|\mathbf p|^{-2}$ in three dimensions. The constants are independent of the starting scale and sublist.

3. **Short separations.** The derivative count in §3 is essential. Each differentiated position supplies a factor of the separation $a$. On bounded transfer boxes its translation commutator costs at most the intermediate energy on the two legs. For large boxes the two short kernels remain spacelike separated. In the exchanged tail terms, decomposition into unit frequency intervals accounts for the loss of exact frequency support after truncation. The interval sums have a fixed counting power. Taking the frequency decay order after the angular order absorbs the additional powers of $|m|/K$. Beyond $K>C(L+a^{-1})$ the factors $(aK)^k$ can be absorbed in the arbitrary tail decay. The center time smear then absorbs the remaining external energy powers. This gives one exponent $B$ independent of the derivative order.

   Energy norm (5), (20) and Descent §2 supply the undifferentiated remainder and equivariant finite-dimensional subtractions. The interpolation step needs $m$ large enough that $(m-k)\delta/(2k)-B\ge\delta/2$, which is possible with this fixed $B$. Thus the derivative remainders are integrable against $da/a$. Local finite differences and the adjoint vacuum bounds give (5) without assuming locality of a projected field.

4. **Boost and descent.** After the corrected boost, a single time test suffices on the transformed energy interval. The lower bound $t_j/24$ for the original null component and the outer charge bound give the asserted even weight. The finite recovery eliminates the gradient before estimation. The segment and higher-spin terms require the powers $b_j^{-3}$ and $b_j^{-5/2}$. The endpoint contributes $O(b_j)$. For fixed $r$, changing to $t_j=r b_j$ gives precisely $r^{-1}$ in (10), hence the integrable cost $dr/r^2$. Taking finite sums before Minkowski avoids any need to choose vectors measurably across sectors.

5. **Hook and common threshold.** The final charge acts on the vacuum curl columns and commutes with the joint spectral restrictions. Its squared norm costs one energy power, giving (12) and retaining the range $\alpha<4$ for the hook. The nested interval sum follows from a geometric series at each positive energy. The contradiction proving (14) uses only the sequential operator estimates of Common cutoffs, which apply to the dyadic sequence once all fixed-band columns are small. The bound on failed tests and monotonicity then give the common $d$ without a uniform tail convergence assumption.

I found no remaining blocking issue in the corrected version. The moment proof does not use the gap conclusion. The final selection argument uses the previously stated operator lift, uniform threshold, Ward and disintegration results. The continuum construction and its November hypotheses remain inputs. This review is of the written proof only. I did not run Lean or certify a numerical threshold.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review` under Li Botao, 27 December 2026 UTC.
