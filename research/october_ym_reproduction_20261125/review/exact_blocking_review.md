# Independent AI review: exact blocking

Task [#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112), `october-pure-reproduction`. Human operator: Li Botao. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Reviewer: ChatGPT, GPT-6 Astra Pro, `identify_october_source`, distinct from root author. Date: 25 November 2026.

Reviewed `../exact_blocking_derivation.md`, SHA-256 `ea91f15fe46505df4c9ff57e66d987a215b68942af5f390cbad57107e5a3bd09`.

## Verdict

Accepted as an exact finite-kernel and normalization derivation from the literal source definitions, after two presentational corrections. The finite identities hold under the source's stated branch and integrability hypotheses. This is not a proof of scale-uniform nonlinear output estimates or a fresh Lean compilation.

## Verification

| Claim | Source-level check |
|---|---|
| Side relation and choices | `StepData.sizes` is exactly `f.val = c.val * patch.L.val`. `Choices` is the product of all site-frame assignments and all bond-point assignments. The full connector depends on the chosen site frames; the derivation retains that dependence. |
| Tag normalization | `chosen` first sums conditional bond tags for each fixed site assignment, then sums site tags. Its proof uses `Fintype.prod_sum`, `frameMass_sum` and `predictorMass_sum`. The finite products and sums in the note match this order. |
| Noise normalization | `penaltyZ_pos` holds for every real beta by positive continuous integrand and compact probability Haar measure. `noise_mass` applies right-Haar invariance to each `u * b⁻¹` and then the finite product integral. The denominator is positive and unchanged. |
| Full kernel | `density_positive` proves nonnegativity; `density_meas`, `density_bound`, `density_integrable` and `density_total` give the five `IsKernel` fields. The bound is uniform in both configurations at this fixed step and beta, with no claim of uniformity across the entire schedule. |
| Vector-valued push | `push_slice` proves integrability for every coarse configuration. `push_integrand` proves product-measure integrability. `push_integral` uses Fubini and requires `CompleteSpace X`. Positivity of the inserted function is not assumed. Real scalar action, rather than an unspecified vector multiplication, is now explicitly identified. |
| Common denominator | Applying the same linear mass identity to the integrable coefficient and the bare vacuum gives the displayed ratio. The coefficient need not itself be a density. The vacuum denominator is positive; no configuration-dependent division of each source is introduced. |
| Every history depth | `History.partition_eq` uses `m <= N`. The terminal case is `Selected.starts`; the recursive case uses `Selected.steps` for `m < N`, actual `Levels.transition_mass`, and the density's integrability from `Selected.represents` and its envelope. |

The author applied the two review requests: identify `A : History G` before the last displayed identity, and state the real scalar action in the vector-valued section. The recorded hash is the corrected version.

Source files read in full for the relevant definitions and proofs: `submission/YM/RG/Block.lean`, `submission/YM/RG/Push.lean`, and the `Levels`, `Rep`, `History.Selected` and `partition_eq` sections of `submission/YM/RG/History.lean`, in committee pin `b379615f559643d30b49fb2e05e1efb83d755fc8`.

The measurable branch construction and all later quantitative output bounds remain upstream analytic obligations. Exact kernel normalization does not by itself close the next-input activity class.
