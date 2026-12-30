import SeaFilter.Average

/-! Domination needs an inequality only between the two exceptional heights. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

variable {v w : ℝ → ℂ}

include hs in
theorem interior_dom (hw : ∀ c ∈ Set.Ioo (0:ℝ) 1, ‖v c‖ ≤ (w c).re) (U : Field s) :
    ‖gathered s v U‖ ≤ (gathered s w U).re := by
  by_cases he : sea s U = 0
  · simp [gathered,he]
  have ha := sea_active s hs he
  rw [gathered,gathered,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sea_nonneg s hs U),
    Complex.re_ofReal_mul,Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (sea_nonneg s hs U)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  by_cases h0 : c = 0
  · simp [h0,(ends ha).1]
  by_cases h1 : c = 1
  · simp [h1,(ends ha).2]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (response_nonneg ha hc),
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (hw c ⟨lt_of_le_of_ne (height_nonneg hc) (Ne.symm h0),
    lt_of_le_of_ne (height_unit ha hc) h1⟩) (response_nonneg ha hc)

variable (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1)
include hs hv bv

theorem dominate (hw : Measurable w) (bw : ∀ c, ‖w c‖ ≤ 1)
    (he : ∀ c ∈ Set.Ioo (0:ℝ) 1, ‖v c‖ ≤ (w c).re) :
    ‖common s v‖ ≤ (common s w).re := by
  have hi : Integrable (fun U => (gathered s w U).re) (links s) := (gathered_ok hs hw bw).re
  have p := (norm_integral_le_integral_norm (gathered s v) (μ:=links s)).trans
    (integral_mono (gathered_ok hs hv bv).norm hi (interior_dom hs he))
  rw [integrated hs hv bv,norm_mul,Complex.norm_real,Real.norm_of_nonneg (scale_pos hs).le,
    integrated_real hs hw bw] at p
  exact le_of_mul_le_mul_left p (scale_pos hs)

theorem contract : ‖common s v‖ ≤ amplitude s := by
  simpa only [unfiltered hs,Complex.ofReal_re] using
    (dominate hs hv bv (w:=fun _ => 1) measurable_const (fun _ => by simp)
      (fun c _ => by simpa using bv c))

#print axioms XuGap.SeaFilter.interior_dom
#print axioms XuGap.SeaFilter.dominate
#print axioms XuGap.SeaFilter.contract

end XuGap.SeaFilter
