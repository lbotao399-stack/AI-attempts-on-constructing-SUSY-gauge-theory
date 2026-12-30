# Step17/18: arbitrary joint-test density, exact positivity and translation receivers

Operator Renko6626; native Dot subagent. Local-only, no Codex, no remote writes,
no score changes. Owner #1639 Step17→18, common adjoint-overlap canonical
hierarchy. Main source checkpoint `81802336ff39a567901c59a19f42c37f84209a6f`;
original Step17 base `79291abedfb9487f0611b92140a3ba7b2ec7365b`; Translations
blob `5f988c639db34254db83b538ce41e709b3d2a66e`, §§1–4 especially (5),(8),(9);
Reflection blob `beb174559c379ad9e4ffc9b8e89671e49aeee1ba`. Owner pin
`6bd1efd2caecae8fc69281ea92b8634e07bde2ed` and existing imported Target
blob `3eae9ed00cd7d846fecfd394bc818743f6308a6a`; owner `967fa99dc901bf0d66349b641fde1156cf62364c`
changes only a docstring. No changes to earlier locked packets.

## Actual checked mathematical results

1. `HalfDensity.lean` has a physical half-support preserving density theorem,
   assuming only unrestricted `ProductDensity` (the exact statement of the
   prior donor `SchwartzKernel.products_dense`, see PORT_SCOPE). For any
   compact set K strictly inside the open positive half, use normal-space
   shrinking and Mathlib's smooth cutoff existence to obtain a compact smooth
   complex cutoff c equal to 1 on K with topological support **strictly** within
   the half. For a compact joint half test, choose one such cutoff per projected
   coordinate support. Multiply joint tests by the product of these cutoffs
   using a verified `SchwartzMap.smulLeftCLM` (the multiplier has temperate
   growth). This CLM fixes the original joint test pointwise; it maps each
   donor compact product to a compact product whose **individual factors**
   have strict-half support. Closed preimage of the closed span then gives
   membership of the compact half test in the closed span of such products.
   Use the previous actual support-preserving `compactCutoff_tendsto` to reach
   every Schwartz strict-half test. This does not require a uniform margin for
   the entire Schwartz word or pairwise distinct coordinates. Each finite
   compact cutoff chooses its own support-preserving bump.
2. `ProductBinding.lean`: explicit Fin-1 continuous linear equivalence maps
   donor one-point tests to the existing tagged physical `Letter.test` of
   type JointTest 1. `productList_word` identifies the exact list of fields
   and ordered product test with the actual canonical Word using the already
   proved `profile_product`. Includes arity zero and repeated labels. A
   strict-half donor product is thereby a genuine `Half` and `toHalf` of the
   earlier physical product receiver, not a disconnected abstract product.
   `hierarchyTranslation_of_product` passes actual common displacement
   covariance on all compact or noncompact tagged product words of the SAME
   canonical continuous hierarchy S to `HierarchyTranslationInvariant S` by
   the closed kernel of the difference of its two CLMs. No assumed arbitrary
   joint translation law or comparison to another hierarchy occurs. The
   product covariance premise uses real displacement (still requires the
   finite-mesh→real limit receiver and physical uniform control); an integer
   microscopic covariance theorem alone does not furnish it.
3. `GramLinearity.lean`: literal `sourceGram` with exact physical label
   reflection and `actualJointTensor` is conjugate-linear in its left joint
   test and complex-linear in its right, at every fixed label array. `JointPSD`
   uses the original product kernel's `YM.Kernel.host`, not an unrelated PSD
   extension. Any finite linear combination of same-label strict-half product
   tests is realized as a vector sum in that host by `vectorSum_measure`:
   inner product equals the actual source Gram on the two summed joint tests.
   This implies PSD for finite families with different arities/labels in their
   respective product spans. `jointPSD_of_product` uses actual support-preserving
   closure membership + first countability to choose a sequence of such spans
   for each word and takes the entrywise PSD limit via `sourceGram_tendsto` and
   the existing finite PSD closure theorem. Thus all arbitrary joint strictly
   positive halfword tests with retained coincidences are covered. The final
   `jointPSD_from_finite_laws` consumes the **same** old/new canonical S,S',
   actual finite `TwoStageScalarLimits` and actual D diagonal/reflection laws
   to invoke the earlier `actualExp_PSD_from_finite_laws`; no independent new
   product PSD hypothesis remains in the composite theorem.
4. `CoeffLinearity.lean` discharges the finite subset algebra part of the
   missing physical product-map regularity: `ProfileLinear` means both
   addition and complex scalar multiplication at every individual test
   position with unchanged label, including all repeated labels. The true
   graded convolution preserves this property by head/twist decomposition;
   the twist depends only on physical field labels. The actual powers and
   factorial exponential retain it (rank unchanged by linear test variation).
   `correction_profileLinear` gives separate linearity of exp(D)⋆Z if D and
   Z are separately linear. `CoeffBounds` proves exact product-weight
   accounting for every positional split, norm of each Koszul sign =1, and
   count of all masks =2^length (including repeats). For ranks ≤N and each
   test assigned a common nonnegative weight p, the bound

       ‖D(w)‖ ≤ A ∏p(letter),     ‖Z(w)‖ ≤ B ∏p(letter)

   with A,B nonnegative and D([])=0 implies the actual corrected bound

       ‖(exp(D)⋆Z)(w)‖ ≤ [2^N B ∑_{n=0}^N (2^N A)^n] ∏p(letter).

   This is a coarse fixed-rank finite algebra bound from actual positional
   convolution and factorial exponent, including N=0. `profileSeminorm m`
   supplies the concrete max of Schwartz seminorms with both derivative and
   weight order ≤m on the actual one-point test. Importantly, this bound uses
   the **connected difference D=C-PC**, not an uncancelled scalar C. Given
   genuine physical suppliers for D, Z and uniform A,B at the relevant
   fixed period/volume stage, the preservation theorem does not add an
   independent regularity assumption on the corrected product coefficient.

## What remains (no overclaim)

The unrestricted donor density proposition is a hypothesis in local Lean
4.32.0, not a compiled/imported 4.19 donor module. A source-pinned port or
compatible dependency graph still needs to supply it. The new theorem proves
half-support preserving density from that exact unrestricted proposition.
The already-existing canonical `Hierarchy` means a continuous linear
functional S(k,labels) on every joint Schwartz space; the transfer results
use **that** same S/S' and equality of actual product source coefficients to
its canonical evaluations. They do not construct the corrected full joint
hierarchy if physical product coefficients alone are present. Kernel theorem
extension in that case requires the actual D/Z separate multilinearity and
uniform product-seminorm bounds, plus their common cutoff→period→volume limit
and identification with the target hierarchy. The finite transfer proves only
preservation, not those physical input bounds or uniformity. No finite copious
source contacts or CFC spin-seam identities are inferred from an abstract
kernel. Existing physical correction equality, finite D no-cross support and
reflection, original PSD, and true common source limits remain necessary.
No complete Step17/18 or final SYM theorem is asserted. No owner score touched.

## Replay

The local proof graph uses Lean 4.32.0, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`,
previously built exact owner project and verified Step18/subset/translation/
no-wrap/actual-exponent/translation-average dependencies; no full rebuild.
`./replay.sh` checks those packet manifests, recompiles all six new modules,
audits every named public declaration (plus each module's own key audits), and
runs a small exact regression. The accompanying SHA256SUMS pins source and
replay script bytes. Prior donor proof files are not included. Independent
review requested on the exact lock.
