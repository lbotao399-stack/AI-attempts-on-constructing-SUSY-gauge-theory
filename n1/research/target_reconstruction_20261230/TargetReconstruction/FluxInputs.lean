import TargetReconstruction.FluxInputs.Algebra
import TargetReconstruction.FluxInputs.Bump
import TargetReconstruction.FluxInputs.Charge
import TargetReconstruction.FluxInputs.Ends
import TargetReconstruction.FluxInputs.Exchange
import TargetReconstruction.FluxInputs.Jump
import TargetReconstruction.FluxInputs.Lattice
import TargetReconstruction.FluxInputs.LatticeConsequences
import TargetReconstruction.FluxInputs.MeanOdd
import TargetReconstruction.FluxInputs.Smear
import TargetReconstruction.Reconstruction
import TargetReconstruction.WardInputs

/-! # The Ward identity and the charges from the flux around one field -/

open Complex MeasureTheory Filter Paper
open scoped Topology InnerProductSpace

namespace TargetReconstruction
open Flux

/-- With the data of `FluxInputs`, the Ward identity holds, and in almost every sector the charge has its limits beside words in all labels. -/
theorem fluxAll (X : FluxInputs) : WardLaws X.o X.G X.δ ∧ FluxInputs.All X :=
  wardFromFlux_all reconstruction bumpNode rotationNode oddNode (commuteNode_of (jumpNode_of exchangeNode) smearNode) adjointCommuteNode sectorCommuteNode
    (positiveNode_of latticeNode) (vanishesNode_of adjointCommuteNode adjointNumberNode (normNode_of latticeNode) meanOddNode) backNode insideNode
    (chargeNode_of adjointCommuteNode (normNode_of latticeNode) meanOddNode) adjointNumberNode X

/-- **The Ward identity of the average and the limits of the currents follow from the flux around one field and one vacuum value.** -/
theorem wardFromFlux : WardFromFlux :=
  wardFromFlux_of reconstruction bumpNode rotationNode oddNode (commuteNode_of (jumpNode_of exchangeNode) smearNode) adjointCommuteNode sectorCommuteNode
    (positiveNode_of latticeNode) (vanishesNode_of adjointCommuteNode adjointNumberNode (normNode_of latticeNode) meanOddNode) backNode insideNode
    (chargeNode_of adjointCommuteNode (normNode_of latticeNode) meanOddNode) adjointNumberNode

/-- In almost every sector there are charges, and the integrals of the current and of its adjoint converge to them between words in all labels. -/
theorem chargeLimits (X : FluxInputs) (T : Theory X.V) (hT : Wightman X.o T) (rT : Regular T) (hc : Continues T X.G)
    (hn : ∀ v, IsNull X.G v → ∀ f, T.field v f = 0) (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V) (dec : Decomposes X.o T hT P F) :
    ∀ᵐ s ∂P, ∃ Q Qstar : Fin 2 → (F s).domain →ₗ[ℂ] (F s).H, Charges X.o (F s) X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y Q Qstar ∧
      ∀ α h, IsChargeSequence h → ∀ ψ ∈ (F s).words Set.univ, ∀ χ ∈ (F s).words Set.univ,
        Tendsto (fun R => ⟪(ψ : (F s).H), (F s).field (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : (F s).H), Q α χ⟫_ℂ) ∧
        Tendsto (fun R => ⟪(ψ : (F s).H), (F s).field (X.o.star (X.j (current X.z X.y 3 (Fin.castAdd 2 α)))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : (F s).H), Qstar α χ⟫_ℂ) :=
  charges_all sectorWard Ward.realWardNode Ward.realRotationNode X (fluxAll X).1 (wardFromFlux X).2 (fluxAll X).2 T hT rT hc hn S P F dec

/-- **The root from the flux.** The target theorem follows from `FluxInputs`, which lists what the other steps still have to supply. -/
theorem superYangMills_of_fluxInputs (X : FluxInputs) : Paper.SuperYangMills :=
  superYangMills_of_wardInputs (X.toWard (wardFromFlux X).1 (wardFromFlux X).2)

end TargetReconstruction
