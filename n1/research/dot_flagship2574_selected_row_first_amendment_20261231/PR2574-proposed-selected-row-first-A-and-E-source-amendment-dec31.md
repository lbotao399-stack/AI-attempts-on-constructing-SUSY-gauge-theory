# Minimal author amendment: exact selected row-first source (proposed, not applied)

Head 7d81afbff42bf8e77c69ba8e62dc60882bc6fc5a. Based on full source proof PR2574-actual-selected-affine-row-mask-F-j-mean-and-long-tail-registration-dec31.md SHAf1c442ed046134b5e6b2359adc07954176e837d4f6ce5209a3f8fa7328df2911. This draft targets actual `expansion.md` §3(A), `fluctuation.md` §1, `rough.md` §5 and retains all current open author status until adopted together with the actual classical bank and prior C′ sources. No user/author branch edits.

## Exact proposed replacement in expansion.md §3(A)

Replace:
> Then the sum of all terms of T that read an active link equals

with:

> First group the short quadratic source by its affine row: each retained squared row is one block, including its frozen-only source pairs when its row reads an active link. The frozen part is the complementary collection of these short row blocks and the other short terms, without duplication. Long terms are kept separately. Then the sum of the selected row blocks and of the other terms which read an active link equals

Retain Eq.(3.1), and insert after its explanation of F and j:

> To make this grouping literal, use the fixed positive finite radius R0 row and the ordered pair residual of the full ℓ square (at least one leg outside R0) for the quadratic base. In the affine rows of fluctuation.md, ℓ^b is cut at b/4 in coarse units. The full kept row and its two-leg source union have diameter at most b/2 plus a fixed stencil halo, hence at most b. If the row meets an active link, all incident mask tests are outside the distance-20b seed region and every local mask of its short source terms is one, by §6.2. Combining the complete short ordered pairs reproduces the nonlinear kept row square exactly, including pairs that use only frozen coordinates. If the row does not meet an active link, leave every original mask of that row in the frozen part. Pairs with a leg beyond b/4 stay as the true exponentially small long labels, with their own masks. This grouping is an identity on the supported selected chart, not a different quadratic approximation. It also applies with the numerical protectors: active plaquettes incident to the row have the protector, and frozen reads are within the kept-test region. The flag set in these numerical formulas is the actual Bad_D(V), held fixed.

## Insert short verification after fluctuation.md (2)

> The exact kept direct vector is √c_d k(V_p). The plaquette product gives k(V_p)=k(barV_p)+D_U a+O(p t²). The exact kept ℓ vector is the transported curvature row at V, and changing its transport to barV adds O(p t²): each path varies by its length times t and multiplies a curvature of size t. For the noise put η₀=U_b Q_b(barV)^−1 and Y=log(Q_b(V)Q_b(barV)^−1)=Q_U a+O(p t²). Then log(U_b Q_b(V)^−1)=log(η₀ exp(−Y))=log η₀−Q_U a+O(p t²). Thus every exact nonlinear vector u_r and its displayed affine row x_r differ by O(p t²); the squared difference is 〈x_r,u_r−x_r〉+|u_r−x_r|²/2=O(p t³), with the same normalized derivatives. The chord/log and chord/sine squared differences begin at degree four. When differentiating U with frozen physical links held, their left logarithms log(V_fr barV_fr(U)^−1) vary in this same chart; they are not separately frozen coordinates. Consequently f_r=x_r(0) is evaluated using the actual held values, and L is restricted to the actual active components. F=Σ_rL_r^T L_r, j=Σ_r L_r^T f_r are exactly the selected row Gram and source. The windows of (4.1) use this F and j, and F ā+j=−εj holds for ā=−Cj; no different precision or center is introduced.

Measure/derivative justification and inherited bank source remain as in the paired classical-recursion/stationary proof proposal. This paragraph does not assert higher degree bounds from only the shrinking chart (A).

## Insert rough residual two-path convention in rough.md §5 Step3/4

> In the residual ε one may keep the ordered source-pair labels of the omitted ℓ square, before summing by endpoints. The masked-support estimates then use the sum of the two actual root-path lengths and their complete support, rather than the endpoint distance alone. With the same exponential kernel bound, summing the coefficients of all such labels whose support meets a fixed bad plaquette costs at most C_j e^{−c_j R0}. This gives the same fine loss estimate in Step3 with hatF=O(L^−2 t): each good curvature is at most t and each actual bad curvature is charged to itself or a true support witness. Do not replace the actual finite b/4 affine row by the independent b/8 energy localization: their difference is a genuine exponentially small path tail.

In Step4 replace the displayed/inline estimate claiming masked ε terms cost C_j ε0 Σ_bad φ_P² r(U_P)² with the actually sufficient bound

```math
C_j\varepsilon_0\sum_{P\ \rm bad}\varphi_P r(U_P)^2
+C_j\varepsilon_0 t'^2\#\{\text{bad}\}.
```

Justification:

> For a pair use φ_P≤e^{κ′d(P,Q)}φ_Q and the inequality (φ_P+φ_Q)|k_P||k_Q|≤C e^{κ′d(P,Q)/2}(φ_P|k_P|²+φ_Q|k_Q|²). The absolute path weight absorbs the extra exponential for the chosen κ′. Bad endpoint contributions sum by the residual row/column bound; good endpoints in masked labels are charged via their actual bad support witness and the preceding hit bound. This is the φ-weighted error used and absorbed by the direct terms at the end of Step4.

This leaves every existing actual degree-two price/positive-row comparison in place. New cubic/quartic masks are handled only by the previously proved fixed-cluster client, not charged as duplicate base energy or independent Gaussian price. Exact whole author owner/strict-mask reentry needed before any status promotion in SOURCES.
