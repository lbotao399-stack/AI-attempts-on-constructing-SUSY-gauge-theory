import SeaMoment.Window

/-! Keep the original vacuum in both terms. The excess is a positive measure. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d C q : ℝ}
  (p : Control μ ν d C) (hq : 0 < q) (eq : q * (1-d) = 1)

theorem fraction_identity (r : FixedRegulator) {x y : ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    SeaZero.volume r y / SeaZero.volume r x * (1-increment r x y) = 1 := by
  have u := vol_positive r hx (h.trans hy)
  have v := vol_positive r (hx.trans h) hy
  unfold increment
  field_simp

include p eq
theorem common_integral {v : X → ℂ} (hv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1) :
    (q:ℂ) * (∫ x, v x ∂ν) - (∫ x, v x ∂μ) =
    (q:ℂ) * (∫ x, v x ∂excessLaw μ ν d) := by
  haveI := excess_finite μ ν d
  haveI := scaled_finite μ (1-d)
  have e : (∫ x, v x ∂ν) = (∫ x, v x ∂excessLaw μ ν d) +
      ((1-d:ℝ):ℂ) * (∫ x, v x ∂μ) := by
    conv_lhs => rw [← split_law p, integral_add_measure (disk_integrable hv bv)
      (disk_integrable hv bv),integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr p.hi)]
    rfl
  rw [e,mul_add,← mul_assoc,← Complex.ofReal_mul,eq,Complex.ofReal_one,one_mul,add_sub_cancel_right]

include hq in
theorem common_bound {v : X → ℂ} (hv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1)
    {E : Set X} (he : MeasurableSet E) (z : ∀ x, x ∉ E → v x = 0) :
    ‖(q:ℂ) * (∫ x, v x ∂ν) - (∫ x, v x ∂μ)‖ ≤ q * ν.real E - μ.real E := by
  haveI := excess_finite μ ν d
  have w : E.indicator v = v := by
    funext x
    by_cases h : x ∈ E
    · exact Set.indicator_of_mem h _
    simp [h,z x h]
  rw [common_integral p eq hv bv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq.le]
  conv_lhs => rw [← w,integral_indicator he]
  have b := norm_integral_le_of_norm_le_const
    (μ:=(excessLaw μ ν d).restrict E) (Eventually.of_forall bv)
  rw [one_mul,Measure.real,Measure.restrict_apply_univ] at b
  refine (mul_le_mul_of_nonneg_left b hq.le).trans_eq ?_
  change q * (excessLaw μ ν d).real E = _
  rw [excess_event p,mul_sub,← mul_assoc,eq,one_mul]

#print axioms XuGap.SeaMoment.fraction_identity
#print axioms XuGap.SeaMoment.common_integral
#print axioms XuGap.SeaMoment.common_bound

end XuGap.SeaMoment
