import TargetThinColours.Local

/-! The third root reading sums exactly the six ordered assignments, with each coincidence excluded before the evaluation. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem three (r : Root N) :
    singlet (fun _ : Fin 3 => r) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
      if a ≠ b ∧ a ≠ k ∧ b ≠ k then
       TargetDistinctPairContacts.mark (place r a) 1 *
        (TargetDistinctPairContacts.mark (place r b) 1 *
         TargetDistinctPairContacts.mark (place r k) 1) else 0 := by
  rw [constant_singlet,sum_colours]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_colours]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_colours]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_unique]
  have aux : ∀ (f : Fin 0 → Fin 3), Function.Injective f :=
    fun _ => Function.injective_of_subsingleton _
  simp [Fin.cons_injective_iff,word,List.ofFn_succ,aux,and_assoc]

theorem diagonal (r : Root N) :
    singlet (fun _ : Fin 0 => r) = 1 := by
  rw [constant_singlet,Fintype.sum_unique,if_pos (Function.injective_of_subsingleton _)]
  simp [word]

end
end TargetThinColours

#print axioms TargetThinColours.three
#print axioms TargetThinColours.diagonal
