import XuGap.ActualU2OriginalDenominator
import XuGap.ActualU1SourceWellDefinedU01
import XuGap.ActualU1GaugeAdmissionU01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace XuGap.ActualU2Flags
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
variable {n:ℕ} [NeZero n]
abbrev Face (n:ℕ) := Site n × {p : Fin 4 × Fin 4 // p.1<p.2}
def faceChord (U:Config n) (p:Face n) : ℝ := ‖(1:Mat2)-plaquette U p.1 p.2.val.1 p.2.val.2‖
def faceFlags (t:ℝ) (U:Config n) : Finset (Face n) := Finset.univ.filter (fun p=>t<faceChord U p)
def flagRegion (t:ℝ) (F:Finset (Face n)) : Set (Config n) := {U|faceFlags t U=F}
theorem faceChord_continuous (p:Face n) : Continuous (fun U:Config n=>faceChord U p) :=
  (continuous_const.sub (plaquette_continuous p.1 p.2.val.1 p.2.val.2)).norm
theorem flagRegion_measurable (t:ℝ) (F:Finset (Face n)) : MeasurableSet (flagRegion t F) := by
  have hEq : flagRegion t F = ⋂ p : Face n, if p∈F then {U|t<faceChord U p} else {U|faceChord U p≤t} := by
    ext U
    simp only [flagRegion,Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h p
      have he : p∈faceFlags t U ↔ p∈F := by rw [h]
      simp only [faceFlags,Finset.mem_filter,Finset.mem_univ,true_and] at he
      by_cases hp:p∈F
      · simp [hp,he]
      · simp [hp,←not_lt,he]
    · intro h
      ext p
      simp only [faceFlags,Finset.mem_filter,Finset.mem_univ,true_and]
      have hp:=h p
      by_cases hF:p∈F
      · simp [hF] at hp ⊢; exact hp
      · simp [hF] at hp ⊢; exact hp
  rw [hEq]
  apply MeasurableSet.iInter
  intro p
  split_ifs
  · exact measurableSet_lt measurable_const (faceChord_continuous p).measurable
  · exact measurableSet_le (faceChord_continuous p).measurable measurable_const
theorem faceFlags_partition (t:ℝ) (g:Config n→ℂ) (U:Config n) :
    (∑ F:Finset (Face n), (flagRegion t F).indicator g U)=g U := by
  rw [Finset.sum_eq_single (faceFlags t U)]
  · simp [flagRegion,Set.indicator_of_mem]
  · intro F _ h
    apply Set.indicator_of_not_mem
    simpa [flagRegion] using Ne.symm h
  · simp
theorem original_word_flag_partition (β m t:ℝ) (k:ℕ) (f:Config n→Fin k→Slot n→ℂ)
    (hf:Continuous f) :
    (∑ F:Finset (Face n), ∫ U in flagRegion t F, (gaugeDensity β U:ℂ)*fieldWord U m k (f U) ∂linkMeasure n)=
    ∫ U, (gaugeDensity β U:ℂ)*fieldWord U m k (f U) ∂linkMeasure n := by
  have hg:=actual_weighted_word_integrable β m k f hf (actual_slack_admitted β)
  let g:=fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)
  simp_rw [←integral_indicator (flagRegion_measurable t _)]
  rw [←integral_finset_sum]
  · exact integral_congr_ae (Filter.Eventually.of_forall (faceFlags_partition t g))
  · intro F _
    exact hg.indicator (flagRegion_measurable t F)
#print axioms faceChord_continuous
#print axioms flagRegion_measurable
#print axioms faceFlags_partition
#print axioms original_word_flag_partition
end
end XuGap.ActualU2Flags
