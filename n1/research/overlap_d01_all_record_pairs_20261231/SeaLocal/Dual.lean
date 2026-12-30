import SeaLocal.Borel
import SeaLocal.Bare

/-! Exact measurable optimizers on the full field and height record, including atoms at zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
variable (r : FixedRegulator) (j k : Slot r.geometry.n)

theorem weight_meas (t : ℝ) : Measurable (weight t) := by
  unfold weight intensity cost
  exact Measurable.sqrt (by fun_prop)

theorem weight_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (c : ℝ) : weight t c ≤ 1/t := by
  have e : t^2 ≤ cost t c := by
    rw [cost]
    exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _))
  rw [weight,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [intensity,div_pow,one_pow,div_le_div_iff₀ ((sq_pos_of_pos ht).trans_le e) (sq_pos_of_pos ht)]
  linarith only [e,mul_nonneg (sq_nonneg c) (sq_nonneg t)]

def saturate (x t : ℝ) : Spectator (bare r) :=
  fun z => (weight t z.2:ℂ) * SeaRows.phase (tag r j k x z)

def selectChange (x t : ℝ) : Spectator (bare r) :=
  fun z => SeaRows.phase (tag r j k t z - tag r j k x z)

theorem saturate_ok (x t : ℝ) :
    Measurable (saturate r j k x t) ∧ ∀ z, ‖saturate r j k x t z‖ = weight t z.2 := by
  refine ⟨(Complex.continuous_ofReal.measurable.comp ((weight_meas t).comp measurable_snd)).mul
    (measurable_phase.comp (measurable_tag r j k x)),fun z => ?_⟩
  rw [saturate,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _ _)]

theorem select_ok (x t : ℝ) :
    Measurable (selectChange r j k x t) ∧ ∀ z, ‖selectChange r j k x t z‖ = 1 :=
  ⟨measurable_phase.comp ((measurable_tag r j k t).sub (measurable_tag r j k x)),
    fun _ => phase_norm _⟩

theorem saturate_exact (x t : ℝ) (U : r.gaugeConfig) :
    read r j k x (saturate r j k x t) U = (weightedTV r j k x t U : ℂ) := by
  rw [read,weightedTV,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [saturate,tag_atom r j k x U hc,mul_assoc,phase_read,Complex.ofReal_mul]

theorem select_exact (x t : ℝ) (U : r.gaugeConfig) :
    read r j k t (selectChange r j k x t) U - read r j k x (selectChange r j k x t) U =
      (differenceTV r j k x t U : ℂ) := by
  rw [read,read,← Finset.sum_sub_distrib,differenceTV,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← mul_sub,selectChange,tag_atom r j k x U hc,tag_atom r j k t U hc,phase_read]

#print axioms XuGap.SeaLocal.weight_meas
#print axioms XuGap.SeaLocal.weight_bound
#print axioms XuGap.SeaLocal.saturate
#print axioms XuGap.SeaLocal.selectChange
#print axioms XuGap.SeaLocal.saturate_ok
#print axioms XuGap.SeaLocal.select_ok
#print axioms XuGap.SeaLocal.saturate_exact
#print axioms XuGap.SeaLocal.select_exact

end XuGap.SeaLocal
