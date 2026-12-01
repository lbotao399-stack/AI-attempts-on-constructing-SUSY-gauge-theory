# Independent review: uniform one-loop matrix remainder

Task #112, `october-pure-reproduction`. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, root. Author reviewed:
ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`.
Date: 25 November 2026. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

**Decision:** accepted for the bounded matrix calculation, supplied-metric
coercivity argument, and family quantifiers stated below. One missing
explicit hypothesis of `Fleet.cool0` was restored before acceptance.
This is a distinct-agent mathematical and source review, not a human
referee report, a Lean execution, or a derivation of every imported
physical input.

## Accepted snapshot

| Artifact | SHA256 |
|---|---|
| `understanding/one_loop_uniform_remainder_derivation.md` | `31b0ef7cb45b9819c050679735c762d71dc9e9e14826939e8014316d05ce6ae6` |
| `understanding/one_loop_uniform_remainder_source_registry.json` | `303afaa53bf7db0821e8d3b540f5d28f0f6e069663dfd3f15fe2c9c8ed8cd37e` |
| `review/one_loop_uniform_remainder_registry_independent_result.json` | `2cec370bff581f070452e27a543f27cfa1aa0f22aa3646239cb5ec1aaf8791a5` |
| `understanding/verify_source_registry.py` | `c9b35cb1cdec4600d3ab1d8c1c91d57646f38b440f4587fe4cb0dbd4d7dc5345` |

The reviewed primary text is committee package
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/`. The registry also matches its
14 whole files against the original archive recorded at
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
The lexical checker records these pins but does not authenticate Git history.

## Proof bodies and calculations checked

1. **The norm and derivative contracts concern the entire matrix.**
   I read `UniformMatrix.slug/vflux`, the product inequality,
   `flux_take`, `flux_price`, and the complete proof of `flux_trace`.
   Its trace cost is the actual finite index cardinality. I read all
   of `OneLoop/Weights.lean`, including `Prick`, `Jam`, `Fiesta`,
   the raw derivative product rules, `Jam.rebounds`, the uniform
   inverse and inverse-difference rules, `dawn`, and the patrol
   conversions. A `Fiesta` witness precedes every family member;
   its analyticity neighborhoods need not have a common radius.
   [Matrix norms][matrix] · [Weighted calculus][weights]

2. **The full inverse calculus has the right multiplication order.**
   Differentiating the exact inverse identity gives the ordered
   first inverse derivative and the two ordered terms of the second
   derivative. The mixed term has coefficient two. The three costs
   are respectively `C`, `A*C^2`, and `2*A^2*C^3+C^2*A`, all
   divided by the positive source scale `a`. Their sum is exactly
   `inverseBill A C`. The source's product cost four bounds the raw
   coefficients `1,2,1`; no Taylor factorial is inserted. The
   complete resolvent difference pays both inverses and the complete
   middle symbol difference. [Actual inverse proof][weights]

3. **The coercivity argument retains all vector directions.**
   I read `Static.range_field`, `Bed.holo`, `pure_grade`, and
   `rug_test`, then `AuxReferences.throne_floor/dais_floor` and
   `Slabs.Stable.safe/bill/stable_real`. The all-period `Floor`
   hypothesis is passed through real-momentum continuity. The exact
   exterior identity supplies both squared terms of the full vector
   norm. The regulator and metric contributions give the lower bound
   `min ε 1 / 1024 * pebWeight p μ` before the complete finite
   matrix is inverted. Cauchy--Schwarz gives `Stable`, injectivity
   gives invertibility, and `Stable.bill` gives the operator norm
   bound. This does not construct the all-period `Floor` input.
   [Real-momentum argument][static] · [Lower bounds][aux]
   · [Full inverse bound][slabs]

4. **The numerical constants are justified.**
   I read `RealGap.terrain_min/throne_pays`, `ColdR`, the
   `cold_safe` proof, and all three `Tall` producers. The two
   regulator cases give `throne ≥ pebWeight/1024`; the comparison
   `T^2 ≤ 64*pebWeight` then yields inverse constants
   `64`, `64*1024 = 65536`, and `65536/(min ε 1)` on scale
   `T^(-2)`, respectively. The source requires `μ > 0`,
   `μ ≤ T`, and the stated real fundamental-domain hypotheses.
   [Regulator inequality][gap] · [Scale and inverses][propagators]

5. **Derivative and regulator powers are accounted for.**
   The Taylor-vanishing argument `dawn` pays each of the first
   three raw derivatives separately. The complete symbol and vertex
   matching contracts are used at their stated orders. The regulator
   proof uses the actual ninth power, its inverse and product rules,
   and all `Week` channels. I also checked the `circleTax`
   recurrence and its induction: the required successive costs are
   `2/σ`, `8/σ^2`, and `64/σ^3`. Fixed strip fees are chosen
   before the family. The note correctly leaves the upstream
   `bed_gain` and `vectorPing` matching proofs as explicit frontiers.
   [Weighted Taylor estimate][weights] · [Regulator construction][propagators]
   · [Strip derivative estimate][oracle]

6. **All four bubble factors and both tadpoles survive.**
   I read `Fleet.cool0`, `brass`, `focus_bill`, `haloControl`,
   and `tadControl`. Equation (27) is an exact ordered telescoping
   identity for all four factors. Each term has weight
   `rimEdge/T^2`; taking the raw second trace derivative contributes
   the additional `T^(-2)`. Thus the final bubble error is exactly
   bounded by `A/T^3 + A*μ^2/T^6`. The bare tadpole has weight
   `T^(-2)` because its unshifted inverse is constant in the
   external parameter; the regulator tadpole has weight
   `μ^2/T^6`. Neither tadpole is discarded.
   [Complete matrix comparison][propagators]

7. **The combined remainder and the family order are exact.**
   I read `Rally.coin`, `Rally.shell`, `getReals`, `Orion`,
   `Hstar`, `BundleS`, `Looming`, `Looms`, both `Waves`
   definitions, and the entire proof of `astronomy`. The vector
   and ghost determinant signs and the external second Taylor
   factorial are retained before the triangle inequality.
   `Rally.shell` chooses exactly
   `max (u*r+x*r+A+B) (A+B+v+y)` after the two bubble and four
   tadpole witnesses. The `Waves1` family includes zero momentum
   with scale `flay+μ`; the `Waves2` subfamily uses `μ ≤ flay`
   and scale `flay`. The constants precede every admissible
   `Orion`, including its regulator, bed, clip, jar, and label.
   Selecting `μ = 1/L.val` later does not change those constants.
   [Combination and family proof][bubbles]

## Clarification applied

The accepted note now states all local shift hypotheses of `cool0`,
including the regulator derivative input `fibP X T (μ^2) G e`.
Its actual two callers obtain this input from `Week`. The previous
phrase “allowed shift” did not explicitly state that separate input.
The displayed calculations and registry did not change.

## Mechanical result and remaining work

The independently rerun registry checker passes **14 files, 228 exact
declaration tokens, 14 original-archive matches, 133 referential edges,
and all lexical negative controls**. The author records 90 contracts,
136 complete proof bodies, and two explicitly partial upstream bodies.
The checker establishes no semantic dependency edges, elaboration,
kernel correctness, or analytic proof. Its `lean_run` and
`proof_verified` fields remain `false`.

This acceptance concerns the calculation conditional on the physical
matching and fee inputs stated in the note. It does not close the
universal metric construction, every jar-fee producer, or the complete
Ward/symmetry argument. The official clean-source verification is a
separate running task with separate receipts.

[matrix]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/UniformMatrix.lean
[weights]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Weights.lean
[static]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Block/Static.lean
[aux]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean
[slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/Slabs.lean
[gap]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/RealGap.lean
[propagators]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Propagators.lean
[oracle]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Shape/LocalOracle.lean
[bubbles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean
