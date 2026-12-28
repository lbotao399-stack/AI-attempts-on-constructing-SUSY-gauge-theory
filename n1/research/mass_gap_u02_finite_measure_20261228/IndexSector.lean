import XuGap.OverlapIndex
import XuGap.ModeSector

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Measurable signed-index flags inside each nullity sector

A continuous representative suffices on the nonzero gauge-weight collar.
All signed indices allowed by the estimates are kept.
-/

open MeasureTheory XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01

variable (r : XuGap.ActualU1FiniteRegulator)

def axialExtension (U : r.gaugeConfig) : Op r.geometry.n :=
  (1/2:ℂ) • (chir - polarityExtension (wilsonH U))

theorem axialExtension_continuous : Continuous (axialExtension r) :=
  continuous_const.smul (continuous_const.sub (polarityExtension_continuous.comp wilsonH_continuous))

theorem axialExtension_eq (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
    axialExtension r U = axialQ U := by
  rw [axialExtension,axialQ_formula,polarityExtension_eq_actual r.beta U
    (actual_slack_admitted r.beta U ha)]

def indexSector (k : ℕ) (j : ℤ) : Set r.gaugeConfig :=
  modeSector r k ∩ {U | indexValue r U = j}

theorem trace_sector (k : ℕ) (j : ℤ) :
    indexSector r k j =
      modeSector r k ∩ {U | (axialExtension r U).trace = (j:ℂ)} := by
  ext U
  rw [indexSector,Set.mem_inter_iff,Set.mem_inter_iff]
  apply and_congr_right
  intro h
  simp only [Set.mem_setOf_eq,axialExtension_eq r U h.1,axial_index r U h.1,Int.cast_inj]

theorem index_measurable (k : ℕ) (j : ℤ) : MeasurableSet (indexSector r k j) := by
  have ht : Continuous (fun U => (axialExtension r U).trace) := by
    unfold Matrix.trace
    apply continuous_finset_sum
    intro i _
    exact (continuous_apply i).comp ((continuous_apply i).comp (axialExtension_continuous r))
  rw [trace_sector]
  exact (sector_measurable r k).inter (isClosed_eq ht continuous_const).measurableSet

theorem index_selection {U : r.gaugeConfig} {k : ℕ} {j : ℤ} (h : U ∈ indexSector r k j) :
    Even k ∧ Even j ∧ |j| ≤ (k:ℤ) := by
  obtain ⟨hm,hj⟩ := h
  change indexValue r U = j at hj
  rw [← hj,← hm.2]
  exact ⟨(physical_leading r U hm.1).2.2.1,index_even r U hm.1,index_bound r U hm.1⟩

theorem vacuum_origin : ∀ᵐ U ∂law r, U ∈ indexSector r 0 0 :=
  (vacuum_sector r).mono fun U h => ⟨h,index_zero r U h.1 h.2⟩

#print axioms XuGap.OriginalMeasure.axialExtension_continuous
#print axioms XuGap.OriginalMeasure.axialExtension_eq
#print axioms XuGap.OriginalMeasure.trace_sector
#print axioms XuGap.OriginalMeasure.index_measurable
#print axioms XuGap.OriginalMeasure.index_selection
#print axioms XuGap.OriginalMeasure.vacuum_origin

end XuGap.OriginalMeasure
