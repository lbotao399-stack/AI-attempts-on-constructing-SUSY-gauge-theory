# Independent source review of the stationary-energy derivation

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`. Reviewed author: `identify_october_source`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

**Result:** no substantive discrepancy was found in the matrix cancellation, signed extension, three norm calculations, or the stated domain and uniformity qualifications. This is a bounded mathematical and source review. It is not a Lean compilation, an independent reconstruction of the producers of every hypothesis, or a verification of all transitive imported estimates.

## Reviewed snapshot

| Artifact | SHA256 |
|---|---|
| `stationary_energy_derivation.md` | `c08e0b5b54dd7d1886e3eb98717fec548c84ef96d4a49321d885b790a2d11891` |
| `stationary_source_registry.json` | `4a41325fc4842c90b7a65cdf2552883c30bf7a5af9b8819f09ff9488a96f6123` |
| `verify_source_registry.py` | `c9b35cb1cdec4600d3ab1d8c1c91d57646f38b440f4587fe4cb0dbd4d7dc5345` |
| `stationary_independent_registry_check.json` | `7683c9559d84a6b59292eb0cebfc7fe19de5a69836c235fe034a79211f19e1d7` |

The primary text read was the committee package at `b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/submission/`. Its registered original files were also compared byte for byte with the original archive at the recorded pin `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The local checker records expected commit pins; it does not authenticate Git history.

## Mathematical checks

| Claim in the derivation | Independently inspected source | Result and exact boundary |
|---|---|---|
| The rooted response preserves the stated stationarity equations | `PREC/TreeMatch.lean`: `straighten`, `extracted`, `centers`, `stays`, `K_kills`, `K_orthogonal`, `stationed`; `PREC/FrameResponse.lean`: `mean`, `probe`, `fixRoot`, `centered`, `root_gradient` | The root correction cancels in `probe S * extracted S F W`. The two annihilation identities use the cochain identity at the appropriate fine and coarse sides. Neither requires an inverse of the complete one-form kinetic matrix. |
| The exact stationary value is the full coarse quadratic matrix | `PREC/TreeMatch.lean`: `action` | The proof uses `S.kernel.penalty_pos` to cancel the scalar inverse. With the source's local residual `D`, the two terms combine as `(probe S * U + D).transpose * K N = K N`. No symmetry or positive gap of `K N` is used for this algebra. |
| The matrix result is the physical color-field result | `Work/F04/Pairing.lean`: `parts_stretch`, `parts_crop`, `counting_inner`; `CONNECTED_ACTIVITY_JETS_E6/Voyage.lean`: `linear_energy` | The physical fine tangent agrees with the rooted response on and off forest trunks. Reindexing the full color inner products introduces no factor of torus cardinality or representation dimension. The derivation itself retains the full color-valued expressions. |
| The action has exactly one half of the quadratic Hessian value | `Gauge/Colors.lean`: `trace_color`, `colorMat_norm`; `Work/F03/Transport.lean`: `price_limit`; `Work/F03/Flat.lean`: `quadratic_limit`, `main_limit`, `noise_limit`, `flat_limit` | The group price contributes `norm squared / 2`; the matrix-to-color normalization cancels the representation-dimension factor. The noise term has `S.kernel.penalty / 2`. These are second-order limits, not nonlinear identities at nonzero fields. |
| The path term equals the specified two-layer metric | `Work/F03/Metric.lean`: `layout_physical`, `ellLine_root`, `metric_pair`; `PREC/Stacks.lean`: `Attached`, `Bed.full`, `Floor` | Summable path coefficients are regrouped by actual torus face. The two layers include the direct curvature term and the entire attached path term. The factorization is supplied by `Floor.roots`, not by the bare data type `Bed`. |
| Signed pullback keeps the same stationary quadratic value | `CONNECTED_ACTIVITY_JETS_E6/Voyage.lean`: `noisecash`, `oriented_energy`; `Work/F03/Flat.lean`: `represent_pulled` | The branch choice is transported with the actual configurations. Equality of the full noise functions gives equality of their quadratic limits. The proof concerns the specified pulled pair; it does not select a replacement fine tangent. |
| Both reconstruction identities hold on their claimed domains | `Next/FLUCTUATIONS/Linear.lean`: `roll_d`, `roll_l`; `CONNECTED_ACTIVITY_JETS_E6/Guide.lean`: `zip_zero_N`; `PREC/Stacks.lean`: `Roll` | `Roll.m` acts on arbitrary two-layer arrays. The third reading vanishes for the actual low `xLin` by `oPart`. `roll_l` allows arbitrary fine and coarse fields. Its replacement of `mean` by `probe` is justified by `d 1 c * d 0 c = 0`, with no deleted field directions. |
| The three equalities imply complete row equality | `Pressure/Rows.lean`: `zip`, `unzip`, `arity`; `CONNECTED_ACTIVITY_JETS_E6/Voyage.lean`: `momentSquares`, `noiseSquares`, `accords` | Both squared norms and the mixed inner product equal the same source quantity `r`. Their complete squared difference sums to `r - 2*r + r = 0`. Nonnegativity gives equality at every row of `Rod c f`, including both fine layers and the noise layer. |
| The nonlinear stationary branch uses the correct invertible operator | `PCalc/Chart.lean`: `Critical`, `Guessed`, `PriceGap`; `Work/F04.lean`: `invertible`, `exists_branch`, `tangent`, `stationary_value`, `answer`; `Work/F04/Choices.lean`: `tested_germ`; `Bid/Station.lean`: `HeatG` | The inverse is the vertical derivative on `AxisChart G F`, obtained from the separately positive free-direction Hessian inequality. Equality of tagged germs gives the same branch for every tag. The mixed Hessian identity fixes its tangent; the zero first derivative removes the second-derivative branch term. `HeatG` states `SameJet 2` with the function `(1/2) * gaugeFiscal`, not an equality of full nonlinear actions. |

The root, sign and norm calculations were checked against proof bodies, not merely declaration names. The derivation's local changes of identifiers are faithful: the high/low metrics are `M,N` in the matrix calculation, while `D` becomes the low bed and `N` becomes the third complete row reading in the separate `accords` calculation. Their domains are stated where the source changes them.

## Quantifiers and uniformity

The following distinctions agree with the source contracts inspected independently:

- `Floor B p n η A` requires both `Numeric` inequalities but does not itself require `η > 0`. The actual construction supplies positive lower constants through `MapPrices.eta_pos` and `Horizon.Suffices.all`. An arbitrary existential `Stamp` is not promoted to a uniform estimate.
- `Teller.Funds` supplies actual path bounds and attachment/roll witnesses. Absolute path summability is used when converting `ellLine` to the periodized metric action. The exact linear identities themselves need no small-field limit.
- `Row.strip η A` is a weighted summability and bound condition for each fixed pair of row labels. It does not sum over both label sets. `Towers.Deep` preserves the exact powers `L.val^2`, `L.val^(1 + l.length)` and `L.val^(2 + l.length)`.
- `Horizon.Suffices` bounds are stage dependent and uniform over the finite torus sides in their quantifiers. They are not claimed to have one common constant over all stages.
- `Kin.Planned.gap` applies to every actual period and forest at a fixed admissible step. `Kin.Planned.critical` supplies a local analytic germ and its tangent; that field does not assert a common neighborhood radius over all periods.
- `Opera.protocol` uses the same actual high and low beds, tower rows and paths at `m < N`. The exact cancellation has not been detached from these physical inputs.

Sources inspected for these distinctions include `PREC/Stacks.lean`, `CellFourier/Circulant.lean`, `Laurent/Eval.lean`, `CellFourier/Shuttle.lean`, `Pressure/Seeds.lean`, `PCalc/Loop.lean`, and `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Opera.lean`.

## Mechanical check and corrections

The independent checker invocation passed with **27 files, 133 exact declaration tokens, and 27 original-archive byte matches**. The negative lexical controls also passed. The checker verifies no semantic supplier edges, performs no elaboration, and invokes no Lean process. Its `proof_verified` and `lean_run` fields are both `false`.

Two display typographical errors in the original draft, `centered` and `flatHess` followed by `!left`, were reported to the author and corrected before the hash above was taken. No mathematical correction was required.

The bounded acceptance does not cover the universal construction of the metric beds and tower rows, the uniform nonlinear implicit-function radii, or the subsequent connected-activity, higher-jet and large-field estimates. Those remain substantial analytic producer work. The reviewed note states this limit explicitly.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
