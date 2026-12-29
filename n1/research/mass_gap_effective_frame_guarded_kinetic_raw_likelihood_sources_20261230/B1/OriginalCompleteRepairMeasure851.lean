import XuGap.ActualRepairInstructionJoint948
import Mathlib.MeasureTheory.Measure.Prod

/-! Actual original complete repair prior as a normalized measure:
cycle color and instruction mark weights, independent site Haar and
continuous priorities. Used as the literal extra record, never a new
physical signed distribution. -/
noncomputable section
namespace XuGap.OriginalCompleteRepairMeasure851
open MeasureTheory
open scoped BigOperators ENNReal
open XuGap.ActualSU2HaarU01 (SU2 haar)
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
open XuGap

variable {T : Type*} [Fintype T] [MeasurableSpace T]

def finiteWeightMeasure (w : T → ℝ) : Measure T :=
  ∑ t, ENNReal.ofReal (w t) • Measure.dirac t

theorem finite_weight_unit (w : T → ℝ) (h : ∀ t, 0 ≤ w t)
    (hs : ∑ t, w t = 1) :
    IsProbabilityMeasure (finiteWeightMeasure w) := by
  constructor
  unfold finiteWeightMeasure
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun t _ => h t),hs,ENNReal.ofReal_one]

variable {C Aux G X : Type*} [Fintype C] [DecidableEq C]
  [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]
  [Nonempty G]

def repairMeasure (len : C → ℕ) [MeasurableSpace (Colours len)]
    [MeasurableSpace (Aux → G)] :
    Measure (Colours len × ((Aux → G) × ((X → SU2) × (X → ℝ)))) :=
  (finiteWeightMeasure (colourWeight len)).prod
    ((finiteWeightMeasure (markWeight (Aux:=Aux) (G:=G))).prod
      ((Measure.pi fun _ : X => haar).prod (Measure.pi fun _ : X => priorities)))

theorem actual_repair_measure_probability (len : C → ℕ)
    [MeasurableSpace (Colours len)] [MeasurableSpace (Aux → G)]
    (h : ∀ c, cycleTotal (len c) ≠ 0) :
    IsProbabilityMeasure (repairMeasure (Aux:=Aux) (G:=G) (X:=X) len) := by
  letI : IsProbabilityMeasure (finiteWeightMeasure (colourWeight len)) :=
    finite_weight_unit _ (fun q => Finset.prod_nonneg fun c _ =>
      cycle_probability_nonnegative (len c) (q c)) (colour_weight_unit len h)
  letI : IsProbabilityMeasure (finiteWeightMeasure (markWeight (Aux:=Aux) (G:=G))) :=
    finite_weight_unit _ (fun a => Finset.prod_nonneg fun z _ =>
      inv_nonneg.mpr (by positivity)) (mark_weight_unit (Aux:=Aux) (G:=G))
  unfold repairMeasure
  infer_instance

theorem actual_append_repair_marginal {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (len : C → ℕ)
    [MeasurableSpace (Colours len)] [MeasurableSpace (Aux → G)]
    (h : ∀ c, cycleTotal (len c) ≠ 0) :
    Measure.map Prod.fst (μ.prod (repairMeasure (Aux:=Aux) (G:=G) (X:=X) len)) = μ := by
  letI := actual_repair_measure_probability (Aux:=Aux) (G:=G) (X:=X) len h
  rw [Measure.map_fst_prod,measure_univ,one_smul]

end XuGap.OriginalCompleteRepairMeasure851
end
#print axioms XuGap.OriginalCompleteRepairMeasure851.finite_weight_unit
#print axioms XuGap.OriginalCompleteRepairMeasure851.actual_repair_measure_probability
#print axioms XuGap.OriginalCompleteRepairMeasure851.actual_append_repair_marginal
