# Fitted seeds suffice for the word measurements

This packet is part of the Lean 4.32 construction of `Paper.SuperYangMills`. It removes the need to supply a second set of statistical estimates for all the derivatives of the fitted columns. The argument starts on the actual cutoff arrays, before taking the torus limit. It keeps the physical weight, the fitted wave map and the placement of the observations.

## Result

Fix the same cutoff, periods, lattice sizes, couplings, energies, waves and seed columns throughout. Assume positive periods tending to infinity, with the lattice size tending to infinity at each fixed period.

* [same_data](TargetBareSeeds/TestsOnly.lean) is an equivalence for **any** two raw realizations of the fitted seeds and of the [derivative family](../target_bare_differences_20270102/README.md). In particular the seed tests are necessary for that family, and they suffice. The numerical test for a reference insertion never has to be repeated with differentiated spectators.
* [same_seed and equivalent](TargetBareSeeds/TestsOnly.lean) remove the choice of realization from the conclusion. The proof uses the already constructed raw realizations to establish both directions. There is no empty universal quantifier in this step.
* [one_inputs and construction](TargetBareSeeds/Root.lean) assemble the original [OneInputs](../target_reconstruction_20261230/TargetReconstruction/Statements/OneInputs.lean) with the original schedule and apply `rootFromOne`. The extraction order, the almost-everywhere parameter and the nonpositive energy guard are preserved.

For fixed numerical data, the exact inputs on the seed side can be inspected in [required](TargetBareSeeds/TestsOnly.lean). They are the physical product bounds, the following four [torus tests](TargetBareSeeds/Transfer.lean), and the [remaining readings](TargetBareSeeds/Residual.lean) on the explicitly extended limit.

| Test | What one supplies | Where the proof transfers it |
| --- | --- | --- |
| Boundedness | Fixed-period bounds for ordered bare seed words | [Ordered](TargetBareSeeds/Ordered.lean) |
| Reference insertions | The original 26 marked tests on the seed side | [Probes](TargetBareSeeds/Probes.lean) |
| Auxiliary comparison | One simultaneous comparison on fitted bare words at each period | [Unfitted](TargetBareSeeds/Unfitted.lean), [Restore](TargetBareSeeds/Restore.lean), [LiftComparison](TargetBareSeeds/LiftComparison.lean) |
| All lengths | The bound for each finite roster on every selected seed limit | [Many](TargetBareSeeds/Many.lean) |

## Scope and evidence

The proof uses the specific derivative family of the preceding packet. It does not show that the physical fit has this form or that arbitrary raw arrays admit it. The fitted seed estimates, the product bounds with the required uniformity, the energy estimates and the physical data inside the final readings still need witnesses. The continuum values on separated derivative words are finite sums of bare seed values. This does not identify the physical fields, prove a Ward identity or settle contact terms.

* [Proof and quantifiers](PROOF.md)
* [Reproduction instructions](RECEIPT.md), [joint import](CheckBareSeeds.lean), [declarations](declarations.tsv) and [axiom reports](axioms.json)

Guo Shaoyang (@guoshaoyang-pku), with OpenAI GPT-6.3 Astra. Follow-up to [#2997](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2997), under [the construction claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8291370521). This packet requests no change of score.
