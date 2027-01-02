import GroupedPaths.DirectedSlots

/-! Every fully resolved assignment has at most one exterior target, even before the signed sum is estimated. Hence the entire output sum costs no dimension factor. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]

def surviving (target : ∀ i, O i → Out)
    (d : ∀ i, SlotChoice (O := O) (P := P) i) : Finset Out :=
  ((List.finRange n).filterMap (fun i => actualAssignedTarget target i (d i))).toFinset

theorem other_word_zero (word : List Out) (out : Finset Out) (ne : word.toFinset ≠ out) :
    actualOutputCoefficient out (openProduct (signedBasis Out) word) = 0 := by
  rw [actualCanonicalCoefficient]
  cases hw : actualCanonicalOpen word with
  | none => rfl
  | some q =>
    obtain ⟨z, v⟩ := q
    have he := List.toFinset_eq_of_perm v word (actualCanonicalOpenData word z v hw).2.1
    simp [he, ne]

variable (a : ∀ i, O i → ℂ) (c : ∀ i j, P i j → ℂ) (target : ∀ i, O i → Out)
    (h : ℝ)

theorem other_output_zero (out : Finset Out) (d : ∀ i, SlotChoice (O := O) (P := P) i)
    (ne : surviving target d ≠ out) :
    generatedActualPayload a c target h out d = 0 := by
  classical
  unfold generatedActualPayload
  apply Finset.sum_eq_zero
  intro t _
  by_cases hmatch : generatedMatch t d
  · unfold actualRecordPathRead markedSlotValue
    unfold generatedMatch at hmatch
    simp only [hmatch, if_true]
    rw [actualOrderedProductFinRange, actualAssignedKernelProduct, smul_smul,
      map_smul, other_word_zero _ _ ne, smul_zero]
  · exact actualRecordPathMismatchZero _ _ _ _ _ _ _ hmatch

theorem output_mass [Fintype Out] (d : ∀ i, SlotChoice (O := O) (P := P) i) :
    (∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) =
      ‖generatedActualPayload a c target h (surviving target d) d‖ := by
  classical
  apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
  intro out _ ho
  rw [other_output_zero a c target h out d (Ne.symm ho), norm_zero]

theorem assigned_bound [Fintype Out]
    (wo : ∀ i, O i → ℝ) (wp : ∀ i j, P i j → ℝ)
    (ho : ∀ i p, ‖a i p‖ ≤ wo i p) (hp : ∀ i j p, ‖c i j p‖ ≤ wp i j p)
    {r : ℝ} (hr : 0 < r)
    (d : ∀ i, SlotChoice (O := O) (P := P) i) :
    (∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ≤ 0 ∨
      (forced accept partner d ∧
      (∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ≤
        ∏ i, price wo wp h r i (d i)) := by
  classical
  rw [output_mass]
  have hterm := actualGeneratedPayloadTerm a c target wo wp h (surviving target d) ho hp d
  unfold actualValidPathBareWeight851 at hterm
  split at hterm
  next valid =>
    refine Or.inr ⟨valid_forces d valid, hterm.trans_eq ?_⟩
    unfold price
    rw [Finset.prod_mul_distrib,
      actualMatchingAuxOnly851 (Function.Embedding.refl (Fin n))
        (fun i => actualPathChoiceKey (d i)) r hr.ne' valid, mul_one]
  next => exact Or.inl hterm

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.surviving
#print axioms XuGap.GroupedPaths.other_word_zero
#print axioms XuGap.GroupedPaths.other_output_zero
#print axioms XuGap.GroupedPaths.output_mass
#print axioms XuGap.GroupedPaths.assigned_bound
