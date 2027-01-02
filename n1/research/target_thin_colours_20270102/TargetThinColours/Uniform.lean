import TargetThinColours.Algebra

/-! Admissible colors in a single site and chirality are exactly the injections into its three physical colors. -/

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
theorem place_injective (r : Root N) : Function.Injective (place r) := by
  intro i k e
  exact congrArg (fun x : Slot N => x.2.1) e

theorem constant_choices (r : Root N) (j : ℕ) :
    choices (fun _ : Fin j => r) = univ.filter (fun u : Fin j → Fin 3 => Function.Injective u) := by
  ext u
  rw [mem_choices,mem_filter, and_iff_right (mem_univ _)]
  exact ⟨fun h _ _ e => h (congrArg (place r) e),fun h => (place_injective r).comp h⟩

theorem no_four (r : Root N) (g : 3 < j) : singlet (fun _ : Fin j => r) = 0 := by
  have e : choices (fun _ : Fin j => r) = ∅ := by
    rw [constant_choices]
    ext u
    have h : ¬ Function.Injective u := by
      intro b
      have w := Fintype.card_le_of_injective u b
      simp only [Fintype.card_fin] at w
      omega
    simp [h]
  rw [singlet,e,sum_empty]

theorem constant_singlet (r : Root N) (j : ℕ) :
    singlet (fun _ : Fin j => r) =
      ∑ u : Fin j → Fin 3, if Function.Injective u then
       word (List.ofFn (place r ∘ u)) 1 else 0 := by
  rw [singlet,constant_choices,sum_filter]
  rfl

end
end TargetThinColours

#print axioms TargetThinColours.place_injective
#print axioms TargetThinColours.constant_choices
#print axioms TargetThinColours.no_four
#print axioms TargetThinColours.constant_singlet
