import D4Bridge.RateTensor
import XuGap.KernelDivision

/-! Read a shell in the original variables. The compression has energy
b while the translation test has radius s. Neither has been scaled. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : PointForm S.resolution.pieces)

def localRead (g : 𝓢(Momentum,ℂ)) (b s : ℝ) :=
  shellRead g s (fun x => S.transport x (originOp A b))

theorem transfer_units (e : ℕ → ℝ) (d : ℝ) (n i : ℕ)
    (g : 𝓢(Momentum,ℂ)) (s : ℝ) :
    shellRead g s (cutOrbit S e (rateArray S e A d) n i) =
      (↑((e i)^(-d)) : ℂ) • localRead A g (e i*n) (s*e i) := by
  rw [localRead,shellRead,shellRead,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  have u : (e i)⁻¹ • shellShift s x = shellShift (s * e i) x := by
    rw [shellShift_apply,shellShift_apply,smul_smul,mul_inv_rev]
    congr 1
    ring
  have b : compressed (S.cut (e i*n)) (rateArray S e A d n n i) =
      (↑((e i)^(-d)) : ℂ) • originOp A (e i*n) := by
    change S.cut _ * ((↑((e i)^(-d)) : ℂ) • physicalPoint A (e i*n) 0) * S.cut _ = _
    rw [mul_smul_comm,smul_mul_assoc,physicalPoint_nested A le_rfl]
    rfl
  rw [cutOrbit,JointSpectrum.moving,b,u,map_smul,smul_comm]

theorem transfer_units_norm (e : ℕ → ℝ) (d : ℝ) (n i : ℕ)
    (g : 𝓢(Momentum,ℂ)) (s : ℝ) (hi : 0 < e i) :
    ‖shellRead g s (cutOrbit S e (rateArray S e A d) n i)‖ =
      ‖localRead A g (e i*n) (s*e i)‖ / (e i)^d := by
  rw [transfer_units,norm_smul (↑((e i)^(-d)) : ℂ) (localRead A g (e i*n) (s*e i)),Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Real.rpow_neg hi.le,div_eq_mul_inv,mul_comm]

#print axioms XuGap.NativeSchwartz.localRead
#print axioms XuGap.NativeSchwartz.transfer_units
#print axioms XuGap.NativeSchwartz.transfer_units_norm
end XuGap.NativeSchwartz
