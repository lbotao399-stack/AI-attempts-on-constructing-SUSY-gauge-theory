import SeaRatio.Excess

/-! Stability under an independent finite factor and under simultaneous disk tests. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d C : ℝ}

theorem control_prod (p : Control μ ν d C) (κ : Measure Y) [IsFiniteMeasure κ] :
    Control (κ.prod μ) (κ.prod ν) d (κ.real Set.univ * C) := by
  haveI := scaled_finite μ (1-d)
  have mass (m : Measure X) [IsFiniteMeasure m] :
      (κ.prod m).real Set.univ = κ.real Set.univ * m.real Set.univ := by
    rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]; rfl
  refine ⟨p.lo,p.hi,?_,?_,?_⟩
  · rw [mass]
    exact mul_le_mul_of_nonneg_left p.bound measureReal_nonneg
  · have t : ENNReal.ofReal (1-d) • κ.prod μ = κ.prod (ENNReal.ofReal (1-d) • μ) := by
      ext E he
      rw [Measure.smul_apply,Measure.prod_apply_symm he,Measure.prod_apply_symm he,
        lintegral_smul_measure]
    rw [t]
    refine Measure.le_iff.mpr fun E he => ?_
    rw [Measure.prod_apply he,Measure.prod_apply he]
    exact lintegral_mono (fun _ => p.minor _)
  · rw [mass,mass]
    linarith only [mul_le_mul_of_nonneg_left p.cost
      (measureReal_nonneg (μ:=κ) (s:=Set.univ))]

theorem disk_range (p : Control μ ν d C) {v : X → ℂ} (hv : Measurable v)
    (bv : ∀ x, ‖v x‖ ≤ 1) :
    ‖(∫ x, v x ∂ν) - (∫ x, v x ∂μ)‖ ≤ d * (C + μ.real Set.univ) := by
  haveI := excess_finite μ ν d
  haveI := scaled_finite μ (1-d)
  have b (m : Measure X) [IsFiniteMeasure m] :
      ‖∫ x, v x ∂m‖ ≤ m.real Set.univ := by
    simpa only [one_mul] using norm_integral_le_of_norm_le_const
      (μ:=m) (Eventually.of_forall bv)
  have h := b (excessLaw μ ν d)
  rw [excess_event p] at h
  rw [← split_law p, integral_add_measure (disk_integrable hv bv) (disk_integrable hv bv),
    integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr p.hi),
    sub_smul,one_smul,← add_sub_assoc,sub_right_comm,add_sub_cancel_right]
  apply le_trans (norm_sub_le _ _)
  rw [norm_smul,Real.norm_of_nonneg p.lo,mul_add]
  exact add_le_add (h.trans p.cost) (mul_le_mul_of_nonneg_left (b μ) p.lo)

#print axioms XuGap.SeaRatio.control_prod
#print axioms XuGap.SeaRatio.disk_range

end XuGap.SeaRatio
