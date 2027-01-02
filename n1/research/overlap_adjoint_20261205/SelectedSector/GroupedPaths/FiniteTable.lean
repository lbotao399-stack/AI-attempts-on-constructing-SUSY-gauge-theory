import GroupedPaths.RestrictedRead
import OriginalActualWickTablePolynomial851

/-! Sum the surviving open path occurrences into their actual output coordinates only after the finite expansion. Distinct paths with identical values or endpoints are counted with multiplicity. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]
open ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable [Fintype Out]
variable (a : ∀ i, O i → ℂ) (c : ∀ i j, P i j → ℂ) (target : ∀ i, O i → Out)
    (h : ℝ)

def toOutput (i : Fin n) (y : Out) (p : O i) : ℂ :=
  if target i p = y then a i p else 0

theorem open_table (u : ∀ i, Finset (O i)) :
    trueOpenKernel (O := fun i => ↥(u i)) (fun i p => a i p.val)
        (fun i p => target i p.val) =
      actualOpenKernel (fun _ => (Finset.univ : Finset Out).toList)
        (fun i y => ∑ p ∈ u i, toOutput a target i y p) (fun _ y => y) (signedBasis Out) := by
  classical
  funext i
  unfold trueOpenKernel actualOpenKernel
  rw [Finset.sum_coe_sort (u i) (fun p => a i p • signedBasis Out (target i p)),
    ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [toOutput, ite_smul]

omit [Fintype Out] [LinearOrder Out] in
theorem pair_table (v : ∀ i j, Finset (P i j)) :
    truePairKernel (P := fun i j => ↥(v i j)) (fun i j p => c i j p.val) h =
      (fun i j => (∑ p ∈ v i j, c i j p)/(h : ℂ)^2) := by
  funext i j
  rw [truePairKernel, Finset.sum_div]
  exact Finset.sum_coe_sort _ (fun p => c i j p / (h : ℂ)^2)

theorem finite_table (u : ∀ i, Finset (O i)) (v : ∀ i j, Finset (P i j)) (out : Finset Out) :
    (∑ d ∈ finiteRoster u v, generatedActualPayload a c target h out d) =
      actualTableRead (fun _ => (Finset.univ : Finset Out).toList)
        (fun i y => ∑ p ∈ u i, toOutput a target i y p)
        (fun i j => (∑ p ∈ v i j, c i j p)/(h : ℂ)^2) (List.finRange n) out := by
  rw [roster_read, originalActualBaseRead, actualTableRead, open_table, pair_table]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.toOutput
#print axioms XuGap.GroupedPaths.open_table
#print axioms XuGap.GroupedPaths.pair_table
#print axioms XuGap.GroupedPaths.finite_table
