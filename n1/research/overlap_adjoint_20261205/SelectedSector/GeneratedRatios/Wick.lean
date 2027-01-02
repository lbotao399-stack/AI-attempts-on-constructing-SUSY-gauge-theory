import GeneratedRatios.Assignment

/-! The measurable component read includes all signed ordered paths, their collisions and the simultaneous rare mask. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open ActualWickOrderedRecords851 ActualWickRecordDecoration851 ActualOrderedPathProduct851
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
open ActualExteriorCoefficientRead851 ActualWickGeneratedBase851 ActualGeneratedComponentIntegrated851
open MeasureTheory
variable {Z Out : Type} [MeasurableSpace Z] [LinearOrder Out] {n : ℕ}
  {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
  (a : Z → ∀ i, O i → ℂ) (c : Z → ∀ i j, P i j → ℂ)
  (target : ∀ i, O i → Out) (h : ℝ) (out : Finset Out)
  (ha : ∀ i p, Measurable fun z => a z i p) (hc : ∀ i j p, Measurable fun z => c z i j p)
variable [∀ i, Fintype (O i)] [∀ i j, Fintype (P i j)]

include ha hc in
theorem base : Measurable (fun z => originalActualBaseRead (a z) (c z) target h out) := by
  classical
  simp_rw [actualGeneratedBaseExact,generatedActualPayload]
  exact Finset.measurable_sum _ fun d _ =>
    Finset.measurable_sum _ fun t _ => record a c target h out ha hc t d

variable {ι κ χ SK : Type} [Fintype κ] [Fintype χ]
  {PT : (i : Fin n) → SK → Type} [∀ i j, Fintype (PT i j)]
  (W : ActualWickValues (Z:=ι → ℝ) (Out:=Out) (O:=O) (PT:=PT))
  (e : κ × χ ↪ ι) (R : ℝ)

theorem mask :
    MeasurableSet {z : ι → ℝ | ∀ i : κ, R^2 ≤ ∑ k : χ, (z (e (i,k)))^2} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)

theorem clipped (ho : ∀ i p, Measurable fun z => W.openCoeff z i p)
    (hp : ∀ i j p, Measurable fun z => W.pairCoeff z i j p) (hs : Measurable W.scalar) :
    Measurable (actualClippedWickValue W (fun z => ∀ i : κ, R^2 ≤ ∑ k : χ, (z (e (i,k)))^2)) := by
  classical
  have v := base W.openCoeff (fun z i j => W.pairCoeff z i (W.key j)) W.target W.h W.out
    ho (fun i j p => hp i _ p)
  exact (hs.mul v).indicator (mask e R)

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.base
#print axioms XuGap.GeneratedRatios.mask
#print axioms XuGap.GeneratedRatios.clipped
