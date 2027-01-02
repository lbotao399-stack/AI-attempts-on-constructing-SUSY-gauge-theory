import TargetThinColours.Fibres

/-! The multiplicities of an ordered root array are the fiber cardinalities. Equal multiplicities determine a reindexing even at coincidences. -/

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

theorem count_row (r : Fin j → Root N) (x : Root N) :
    (List.ofFn r).count x = Fintype.card (Row r x) := by
  rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange j).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  simp [Row, Fintype.card_subtype]

theorem reindexing {r : Fin j → Root N} {s : Fin k → Root N}
    (h : (List.ofFn r).Perm (List.ofFn s)) :
    ∃ e : Fin j ≃ Fin k, r = s ∘ e := by
  let a : ∀ x, Row r x ≃ Row s x := fun x =>
    Fintype.equivOfCardEq (by rw [← count_row,← count_row,h.count_eq])
  let e := (Equiv.sigmaFiberEquiv r).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv s))
  refine ⟨e,funext fun i => ?_⟩
  exact (a (r i) ⟨i,rfl⟩).property.symm

theorem singlet_reindex {k : ℕ} (s : Fin k → Root N) (e : Fin j ≃ Fin k) :
    singlet (s ∘ e) = singlet s := by
  unfold singlet choices
  simp only [sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin 3))) _ _ ?_
  intro u
  change (if Function.Injective (placeAll s u) then word _ 1 else 0) =
    if Function.Injective (placeAll s u ∘ e) then word (List.ofFn (placeAll s u ∘ e)) 1 else 0
  by_cases hi : Function.Injective (placeAll s u)
  · rw [if_pos hi,if_pos (hi.comp e.injective)]
    refine perm_word ((List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hi)
      (List.nodup_ofFn.mpr (hi.comp e.injective))).mpr ?_)
    intro x
    simp only [List.mem_ofFn,Function.comp_apply]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e.symm i,by simpa using hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨e i,hi⟩
  · rw [if_neg hi,if_neg (fun hf => hi (hf.of_comp_right e.surjective))]

theorem regroup {r : Fin j → Root N} {s : Fin k → Root N}
    (h : (List.ofFn r).Perm (List.ofFn s)) : singlet r = singlet s := by
  obtain ⟨e,rfl⟩ := reindexing h
  exact singlet_reindex s e

end
end TargetThinColours

#print axioms TargetThinColours.count_row
#print axioms TargetThinColours.reindexing
#print axioms TargetThinColours.singlet_reindex
#print axioms TargetThinColours.regroup
