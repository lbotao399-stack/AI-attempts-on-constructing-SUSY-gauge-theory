import XuGap.ForwardRepairRead
import XuGap.OriginalCompleteRepairMeasure851

/-!
# Equality with the independent sum-of-atoms construction
-/

noncomputable section
open MeasureTheory
open XuGap.ActualRepairInstructionJoint948
open XuGap.OriginalCompleteRepairMeasure851
namespace XuGap.Forward

theorem table_match {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (w : I → ℝ) : table w = finiteWeightMeasure w := by
  classical
  ext E hE
  rw [table,withDensity_apply _ hE,← lintegral_indicator hE,lintegral_count,tsum_fintype,
    finiteWeightMeasure,Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ E
  · simp only [Set.indicator_of_mem hi,Measure.smul_apply,Measure.dirac_apply_of_mem hi,
      smul_eq_mul,mul_one]
  · simp [Set.indicator_of_not_mem hi,Measure.smul_apply,Measure.dirac_apply' _ hE,hi]

variable {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
    (A G X : Type) [Fintype A] [DecidableEq A] [Fintype G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G]

theorem repair_match : auxiliaryLaw len A G X = repairMeasure (Aux := A) (G := G) (X := X) len := by
  rw [auxiliaryLaw,table_match,table_match]
  rfl

variable {A G X}

theorem registered_read [Nonempty G] (hl : ∀ c, 2 ≤ len c)
    {F : Repair len A G X → ℂ} {M : ℝ} (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ M) :
    (∫ z, F z ∂repairMeasure (Aux := A) (G := G) (X := X) len) =
      repairAuxRead len (fun q m g t => F (q,m,g,t)) := by
  rw [← repair_match]
  exact auxiliary_integral len hl hf hb

#print axioms XuGap.Forward.table_match
#print axioms XuGap.Forward.repair_match
#print axioms XuGap.Forward.registered_read

end XuGap.Forward
