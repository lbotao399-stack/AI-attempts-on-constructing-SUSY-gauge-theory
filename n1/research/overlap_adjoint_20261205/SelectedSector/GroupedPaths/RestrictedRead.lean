import GroupedPaths.FiniteRoster

/-! Functoriality under finite restrictions of the literal path types. The ordered product, record and exterior target are unchanged for every surviving assignment. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]

variable (u : ∀ i, Finset (O i)) (v : ∀ i j, Finset (P i j))

theorem restricted_decoration (i : Fin n)
    (d : SlotChoice (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k)) i) :
    generatedSlotDecoration i (embedSlot u v i d) = generatedSlotDecoration i d := by
  rcases d with p | ⟨⟨j, p⟩ | p⟩ <;> rfl

variable (a : ∀ i, O i → ℂ) (c : ∀ i j, P i j → ℂ) (target : ∀ i, O i → Out)
    (h : ℝ)

theorem restricted_value (i : Fin n)
    (d : SlotChoice (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k)) i) :
    assignedTrueKernel a c target h i (embedSlot u v i d) =
    assignedTrueKernel (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k))
      (fun j p => a j p.val) (fun j k p => c j k p.val)
      (fun j p => target j p.val) h i d := by
  rcases d with p | ⟨⟨j, p⟩ | p⟩ <;> rfl

theorem restricted_payload (out : Finset Out)
    (d : ∀ i, SlotChoice (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k)) i) :
    generatedActualPayload a c target h out (embedRoster u v d) =
    generatedActualPayload (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k))
      (fun j p => a j p.val) (fun j k p => c j k p.val)
      (fun j p => target j p.val) h out d := by
  classical
  unfold generatedActualPayload
  apply Finset.sum_congr rfl
  intro t _
  simp only [actualRecordPathRead, markedSlotValue, embedRoster,
    Function.Embedding.coeFn_mk, restricted_decoration, restricted_value]

theorem roster_read (out : Finset Out) :
    (∑ d ∈ finiteRoster u v, generatedActualPayload a c target h out d) =
    originalActualBaseRead (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k))
      (fun j p => a j p.val) (fun j k p => c j k p.val)
      (fun j p => target j p.val) h out := by
  rw [finiteRoster, Finset.sum_map, actualGeneratedBaseExact]
  exact Finset.sum_congr rfl (fun d _ => restricted_payload u v a c target h out d)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.restricted_decoration
#print axioms XuGap.GroupedPaths.restricted_value
#print axioms XuGap.GroupedPaths.restricted_payload
#print axioms XuGap.GroupedPaths.roster_read
