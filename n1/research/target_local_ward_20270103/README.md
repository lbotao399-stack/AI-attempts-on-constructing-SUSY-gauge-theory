# The local scalar on the actual SU(2) patch

The deterministic part of [Local §2](../overlap_adjoint_20261205/overlap_division_local_dec24.md#L301-L355) uses the first two derivatives at the identity. Here the field, gauge transformation, links and Pauli arcs are the ones of the formal project. We prove cancellation from invariance and support, give a converse on arbitrary periodic patches, and derive the deterministic six-derivative estimate.

[Proof](PROOF.md) · [CheckLocalWard](CheckLocalWard.lean) · [Reproduction](RECEIPT.md) · [Upstream](upstream.tsv) · [Declarations](declarations.tsv) · [Axioms](axioms.json)

## Which directions cancel?

* At the identity the gradient vanishes and the Hessian annihilates every variation that is a site gradient on the patch, against **any** other variation. The [local law](TargetLocalWard/Patch.lean) suffices. Both [ordered Pauli coordinates](TargetLocalWard/Field.lean) and [the matrix exponential](TargetLocalWard/Coordinates.lean) give the [same Hessian](TargetLocalWard/Independence.lean) whenever both pullbacks are twice continuously differentiable there.
* The converse uses one [sum of Wilson loop deficits](TargetLocalWard/Detector.lean) for the patch. Its quadratic form is exactly the sum of squared periods of the three colour components. Its kernel is precisely the common kernel of all real smooth local readings in the [universal test](TargetLocalWard/Equivalence.lean). The theorem quantifies over six times continuously differentiable readings and uses one such reading to detect every failure.
* [Four tests](TargetLocalWard/LiftCriterion.lean) of this **same** sum at one fixed Pauli colour decide whether the patch admits a lift and hence allows removal of every field constant by link type. This works also for disconnected patches. The [operator estimate](TargetLocalWard/Pullback.lean) controls the Hessian after any bounded linear response by the original Hessian norm times the loop Hessian norm after that response.
* A [winding trace](TargetLocalWard/Winding.lean) has second derivative \(N^2\) on a constant direction. Even a [lifted plaquette](TargetLocalWard/Plaquette.lean) has second derivative one on an affine direction. The additional affine-pair hypothesis of [Spin Gaussian §5](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md#L476-L550) needs its own proof.

## Quantitative use

[short_scalar](TargetLocalWard/Estimate.lean) takes a finite matrix of real response rows on the original links. Suppose its absolute row sums are at most \(C/L\), and the deviations on the patch from one profile per colour and link type have absolute row sums at most \(C/L^2\). For \(0\le C\le L\), \(L\ge1\), the Hessian bound at zero is \(MC^2/L^4\). For orders zero through six on the unit ball the bound is \(M(C^3+C^2)/L^3\). Here \(M\) controls the old Hessian at zero and only derivatives three through six on the response image. The scalar vanishes at identity and the stated patch, lift and smoothness conditions apply.

These results do not bound the number or lengths of the chosen detecting loops uniformly in the period. The renormalization group still has to supply actual response estimates, charts with the required domain and costs, the integration with noise, and normalized interacting histories. This is a contribution to the construction. No score change is proposed.

[Work claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8311709360) for [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap. Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra and Gemini Neon research cross-checks on public inputs.
