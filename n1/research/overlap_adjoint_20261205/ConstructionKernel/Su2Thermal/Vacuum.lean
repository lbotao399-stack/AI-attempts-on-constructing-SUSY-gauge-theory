import Su2Thermal.Reality

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/MassInvertible.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open scoped Matrix.L2OpNorm
variable {n : Shape}

theorem ordered_unit (A : Op n) : IsUnit (orderedMatrix A) ↔ IsUnit A := by
  change IsUnit (Matrix.reindex (slotOrder n) (slotOrder n) A) ↔ IsUnit A
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det,Matrix.det_reindex_self]

attribute [local instance] slot_nonzero

theorem charge_unit (e : Even n.space) : IsUnit (charge (n := n)) := by
  rw [← ordered_unit,← pfaffian_ne_iff _ (slot_even n) (skew_lifted_charge n),
    charge_orientation e]
  exact one_ne_zero

variable (β : ℝ) (U : Config n) (m : ℝ)

theorem vacuum_detects_unit (e : Even n.space) (ha : gaugeDensity β U ≠ 0) :
    vacuum U m ≠ 0 ↔ IsUnit (massive U m) := by
  rw [vacuum,pfaffian_ne_iff _ (slot_even n) (skew_majorana β U m ha),ordered_unit,
    majoranaMatrix,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.isUnit_iff_isUnit_det]
  exact and_iff_right (charge_unit e)

theorem unitary_factor (ha : gaugeDensity β U ≠ 0) :
    star (chir * polarity (wilsonH U)) * (chir * polarity (wilsonH U)) = 1 := by
  rw [star_mul,chir_star,polarity_star β U ha,mul_assoc,← mul_assoc chir,chir_sq,one_mul,
    polarity_sq β U ha]

theorem mass_decomposition (hm : 0 < m) :
    massive U m = (((1+m)/2:ℝ):ℂ) •
      (1 - (((m-1)/(1+m):ℝ):ℂ) • (chir * polarity (wilsonH U))) := by
  have ht : (1+m:ℝ) ≠ 0 := by positivity
  have he : ((1+m)/2:ℝ) * ((m-1)/(1+m)) = (m-1)/2 := by field_simp; ring
  unfold massive overlap
  rw [smul_sub,smul_smul,smul_smul,← Complex.ofReal_mul,he]
  push_cast
  module

theorem massive_unit (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) : IsUnit (massive U m) := by
  rw [mass_decomposition U m hm, Algebra.smul_def]
  refine IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_))
    (isUnit_one_sub_of_norm_lt_one ?_)
  · exact_mod_cast (show (1+m)/2 ≠ 0 by positivity)
  · rw [norm_smul,Thermal.ActualU1MatrixSpectralU01.unitary_norm _ (unitary_factor β U ha),
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1+m by linarith)]
    rw [div_lt_one (by linarith), abs_lt]
    constructor <;> linarith

theorem vacuum_nonzero (e : Even n.space) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) :
    vacuum U m ≠ 0 :=
  (vacuum_detects_unit β U m e ha).mpr (massive_unit β U m ha hm)

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/VacuumSign.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open Thermal.ActualU1SourceWellDefinedU01
variable {n : Shape}

theorem mass_continuous (U : Config n) : Continuous (fun m => majoranaMatrix U m) := by
  unfold majoranaMatrix massive
  exact continuous_const.mul ((Complex.continuous_ofReal.smul continuous_const).add
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const))

theorem vacuum_continuous (U : Config n) : Continuous (vacuum U) := by
  apply orderedWord_continuous (slotCount n) 0
    (fun m => orderedMatrix (majoranaMatrix U m)) (fun _ j => Fin.elim0 j) _ continuous_const
  apply continuous_matrix
  intro i j
  exact (continuous_apply _).comp ((continuous_apply _).comp (mass_continuous U))

variable (β : ℝ) (U : Config n) (e : Even n.space) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem vacuum_positive (m : ℝ) (hm : 0 < m) : 0 < (vacuum U m).re := by
  let f := fun t => (vacuum U t).re
  have hf : Continuous f := Complex.continuous_re.comp (vacuum_continuous U)
  by_contra! h
  have hz : (0:ℝ) ∈ Set.uIcc (f m) (f 1) := by
    apply Set.mem_uIcc_of_le
    · exact h
    · simp [f,unit_mass_vacuum e]
  obtain ⟨t,ht,htz⟩ := intermediate_value_uIcc hf.continuousOn hz
  have hp : 0 < t := lt_of_lt_of_le (lt_min hm zero_lt_one) ht.1
  apply vacuum_nonzero β U t e ha hp
  rw [← Complex.conj_eq_iff_re.mp (vacuum_real β U t e ha)]
  change (f t:ℂ) = 0
  rw [htz,Complex.ofReal_zero]

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/HaarSupport.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open MeasureTheory Thermal.ActualU1AdjointAlgebraU01 Thermal.ActualU1GaugeContinuityU01

theorem links_full (n : Shape) : Measure.IsOpenPosMeasure (linkMeasure n) := by
  letI := gauge_full
  unfold linkMeasure
  infer_instance

theorem links_probability (n : Shape) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

theorem density_nonneg {n : Shape} (β : ℝ) (U : Config n) : 0 ≤ gaugeDensity β U := by
  refine prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => ?_)))
  split
  · exact plaquette_nonneg _ _
  · exact zero_le_one

theorem density_at_one (n : Shape) (β : ℝ) :
    0 < gaugeDensity β (1:Config n) := by
  refine prod_pos (fun _ _ => prod_pos (fun _ _ => prod_pos (fun _ _ => ?_)))
  split
  · simp only [plaquette,Pi.one_apply,fund_one,star_one,one_mul,plaquetteWeight]
    exact mul_pos (Real.exp_pos _) collar_at_one
  · exact zero_lt_one

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/SignedWeights.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open MeasureTheory Thermal.ActualU1AdmittedPolarityU01 Thermal.ActualU1SourceWellDefinedU01
variable (r : Thermal.ActualU1FiniteRegulator)

def massWeight (m : ℝ) (U : r.gaugeConfig) : ℝ :=
  gaugeDensity r.beta U * (vacuum U m).re

theorem mass_cast (m : ℝ) (U : r.gaugeConfig) :
    (massWeight r m U : ℂ) = (gaugeDensity r.beta U : ℂ) * vacuum U m := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [massWeight,ha]
  rw [massWeight,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp
    (vacuum_real r.beta U _ r.geometry.even ha)]

theorem mass_weight_continuous (m : ℝ) : Continuous (massWeight r m) := by
  have hc : Continuous (fun U : r.gaugeConfig => (massWeight r m U:ℂ)) := by
    simpa only [mass_cast,fieldWord_empty] using
      actual_weighted_word_continuous r.beta m 0
        (fun (_:r.gaugeConfig) (j:Fin 0) => Fin.elim0 j) continuous_const
        (fun U h => actual_slack_admitted r.beta U h)
  exact Complex.continuous_re.comp hc

theorem mass_integrable (m : ℝ) :
    Integrable (massWeight r m) (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact (mass_weight_continuous r m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mass_denominator (m : ℝ) :
    denominator (n := r.geometry.n) r.beta m =
      ((∫ U, massWeight r m U ∂linkMeasure r.geometry.n : ℝ):ℂ) := by
  rw [← integral_complex_ofReal]
  simp only [denominator,mass_cast]

theorem positive_mass_weight (m : ℝ) (hm : 0 < m) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) : 0 < massWeight r m U :=
  mul_pos (lt_of_le_of_ne (density_nonneg _ _) ha.symm)
    (vacuum_positive r.beta U r.geometry.even ha m hm)

theorem nonnegative_mass_weight (m : ℝ) (hm : 0 < m) (U : r.gaugeConfig) :
    0 ≤ massWeight r m U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [massWeight,ha]
  exact (positive_mass_weight r m hm U ha).le

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/PartitionIndex.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open MeasureTheory
variable (r : Thermal.ActualU1FiniteRegulator)

def massZ (m : ℝ) := (denominator (n := r.geometry.n) r.beta m).re

theorem massZ_eq (m : ℝ) :
    massZ r m = ∫ U, massWeight r m U ∂linkMeasure r.geometry.n := by
  rw [massZ,mass_denominator r m,Complex.ofReal_re]

theorem massZ_cast (m : ℝ) :
    (massZ r m:ℂ) = denominator (n := r.geometry.n) r.beta m := by
  rw [massZ_eq,mass_denominator r m]

variable (m : ℝ) (hm : 0 < m)
include hm

theorem massZ_pos : 0 < massZ r m := by
  letI := links_full r.geometry.n
  letI := links_probability r.geometry.n
  rw [massZ_eq]
  exact (mass_weight_continuous r m).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (nonnegative_mass_weight r m hm)
    (positive_mass_weight r m hm 1 (density_at_one r.geometry.n r.beta).ne').ne'

end Thermal.OriginalMeasure
end
end
