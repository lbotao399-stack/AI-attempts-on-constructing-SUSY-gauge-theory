import SeaFilter.Gather

/-! Read the positive trace coefficients on one prescribed neighbouring pair. The original vacuum divides the whole integral. -/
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

def scale (s : ActualU1ResidualStage) : ℝ :=
  8 * (Fintype.card (Slot s.reference.geometry.n) : ℝ) * s.Z.re

include hs in
theorem scale_pos : 0 < scale s :=
  mul_pos (by positivity) (stage_positive s hs)

variable {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1)
include hs hv bv

theorem axis_total (i : Fin 4) :
    (∫ U, (ft s i v U + conj (ft s i (dual v) U)) ∂links s) / s.Z =
      2 * ((Fintype.card (Slot s.reference.geometry.n) : ℂ) * common s v) := by
  have hi : Integrable (fun U => conj (ft s i (dual v) U)) (links s) := by
    simpa only [Pi.sub_def, add_sub_cancel_left] using (pair_ok hs hv bv i).sub (ft_ok hs hv bv i)
  rw [integral_add (ft_ok hs hv bv i) hi,add_div,flip_trace hs,two_mul]
  change traceRead s (fun U => insert U i v) + _ = _
  rw [trace_slot hs hv bv,each_fixed hs hv bv]

theorem integrated :
    (∫ U, gathered s v U ∂links s) = (scale s : ℂ) * common s v := by
  have hz : (s.Z.re : ℂ) = s.Z := Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  have ne : s.Z ≠ 0 := hz ▸ (Complex.ofReal_ne_zero.mpr (stage_positive s hs).ne')
  simp_rw [gather_eq hs]
  rw [integral_finset_sum Finset.univ (fun i _ => pair_ok hs hv bv i)]
  apply mul_right_cancel₀ (inv_ne_zero ne)
  rw [← div_eq_mul_inv,← div_eq_mul_inv,Finset.sum_div]
  simp only [axis_total hs hv bv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [scale,Complex.ofReal_mul,hz,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  field_simp
  ring

theorem integrated_real :
    (∫ U, (gathered s v U).re ∂links s) = scale s * (common s v).re := by
  have hr : (∫ U, (gathered s v U).re ∂links s) = (∫ U, gathered s v U ∂links s).re :=
    integral_re (gathered_ok hs hv bv)
  rw [hr,integrated hs hv bv,Complex.re_ofReal_mul]

#print axioms XuGap.SeaFilter.scale
#print axioms XuGap.SeaFilter.scale_pos
#print axioms XuGap.SeaFilter.axis_total
#print axioms XuGap.SeaFilter.integrated
#print axioms XuGap.SeaFilter.integrated_real

end XuGap.SeaFilter
