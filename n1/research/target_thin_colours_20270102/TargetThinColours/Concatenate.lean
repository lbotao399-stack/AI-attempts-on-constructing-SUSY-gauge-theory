import TargetThinColours.Index

/-! Separation is by site and chirality. It factors the Grassmann insertion before the common integration. -/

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
variable {k : ℕ}

theorem append_places (r : Fin j → Root N) (s : Fin k → Root N)
    (a : Fin j → Fin 3) (b : Fin k → Fin 3) :
    List.ofFn (placeAll (Fin.append r s) (Fin.append a b)) =
      List.ofFn (placeAll r a) ++ List.ofFn (placeAll s b) := by
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext i
    change place ((Fin.append r s) (Fin.castAdd k i)) ((Fin.append a b) (Fin.castAdd k i)) = _
    rw [Fin.append_left,Fin.append_left]
    rfl
  · simp [placeAll]
    rfl

theorem split_placements {r : Fin j → Root N} {s : Fin k → Root N}
    (d : ∀ i l, r i ≠ s l) (a : Fin j → Fin 3) (b : Fin k → Fin 3) :
    Function.Injective (placeAll (Fin.append r s) (Fin.append a b)) ↔
    Function.Injective (placeAll r a) ∧ Function.Injective (placeAll s b) := by
  simp only [← List.nodup_ofFn,append_places,List.nodup_append]
  have aux : ∀ x ∈ List.ofFn (placeAll r a), ∀ y ∈ List.ofFn (placeAll s b), x ≠ y := by
    intro x hx y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hy
    exact fun e => d i l ((place_eq_iff _ _ _ _).mp e).1
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,aux⟩⟩

theorem append_singlet {r : Fin j → Root N} {s : Fin k → Root N}
    (d : ∀ i l, r i ≠ s l) :
    singlet (Fin.append r s) = singlet r * singlet s := by
  unfold singlet choices
  simp only [sum_filter]
  rw [← Equiv.sum_comp (Fin.appendEquiv j k) (fun a =>
    if Function.Injective (placeAll (Fin.append r s) a) then
      word (List.ofFn (placeAll (Fin.append r s) a)) 1 else 0),
    Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  change (if Function.Injective (placeAll _ (Fin.append a b)) then
      word (List.ofFn (placeAll _ (Fin.append a b))) 1 else 0) = _
  simp only [split_placements d,append_places]
  by_cases h : Function.Injective (placeAll r a) <;>
    by_cases g : Function.Injective (placeAll s b) <;> simp [h,g,word]

end
end TargetThinColours

#print axioms TargetThinColours.append_places
#print axioms TargetThinColours.split_placements
#print axioms TargetThinColours.append_singlet
