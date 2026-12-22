# Scope review: sparse thermal winding and terminal prediction

Issue #305, adjoint overlap C14/C18. Human operator: Li Botao. Reviewer: OpenAI Codex GPT-6 Luna, `/root/winding_scope_dec22` (AI scope review), 22 December 2026 UTC.

Reviewed commit `5f0d3397b8e6d29bf49c4e00fe03c746275aaed1` against input main `0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe`, with the C14/C18 acceptance and #720–722 unchanged. This is a scope review; it does not change grades.

## Scope finding

The winding-law note proves a substantive unconditional result for its stated observable. Under the original complete positive-Majorana terminal-top law, a path is sampled independently of the fields by sparse local staple replacements. The path-averaged interval discrepancy is bounded uniformly for each field statistic $0\le F_N\le1$. The subsequent almost-sure deterministic-path statement is for each prescribed countable list of such statistics, including the scalar observables used in the gap note. This is not a configuration-selected path theorem.

The observable is nevertheless changed. The path contains sparse detours and measures the product of fine links along that path. Agreement with the straight winding on flat fields does not identify the two products on rough fields under the complete interacting measure. The proof explicitly disclaims transfer to the undeformed straight product and to a prescribed product of retained terminal links. Therefore the new angular theorem cannot be described as an angular law for the originally prescribed straight winding. No such claim is made in the reviewed text; keep that limitation in any summary or handoff.

The gap note correctly separates the proved angular input from the missing spectral estimate. It proves that the small symmetric scalar-prediction budget of #722 cannot hold eventually for these sparse-detour curves, while preserving #722's conditional implication. This obstruction is specific to the chosen observable and does not refute the implication or establish failure for every possible holonomy. The alternative one-sided estimate is valid as a conditional probability bound, but its displacement term is not bounded by the angular theorem. An angular law alone does not constrain the actual least singular value $a_b$.

## C14/C18 and score

These notes do not meet the unchanged C14 acceptance: they do not prove physical-resolution integrability for the complete admitted source family, nor its needed full normalized source estimate retaining near-zero quartets and saturated sectors. The complete terminal-top law retains those sectors in this calculation, but a single least-singular-value event and a changed-path angle do not provide the required source norm or source-to-partition comparison.

They do not meet C18 either. No extensive vacuum contribution is extracted along the scale induction, and no uniform normalized retained-source bound or numerator/denominator cancellation is proved. The finite program checks algebraic identities and rational inequalities in its executed cases; it does not certify the analytic probability, path, or volume-uniform estimates.

Recommendation: record this as a useful angular supplier and a scope obstruction to the symmetric prediction route on these paths. Keep C14 and C18 at their existing grades and statuses. Do not promote the path-average estimate to the original straight observable, and do not count the obstruction as evidence that the complete terminal probability is small or zero.

## Next open estimate

For the present terminal-probability route, the next useful estimate is a uniform upper bound on the one-sided displacement $V_{b,*}^{\rm top}$ (or $V_b^{\rm top}$) in (7) of `overlap_winding_gap_dec22.md`, under the same complete terminal-top law and for the fixed selected paths. The physical score remainder in #722, $\mathbb E_b^{\rm top}|XH_{b,c_N}|^2$, remains a separate required input if using its stated sufficient criterion. Neither input is supplied here. Beyond that single terminal coefficient, C14 still requires the full physical source-integrability estimate; C18 still requires the same-induction normalization and source-ratio control.
