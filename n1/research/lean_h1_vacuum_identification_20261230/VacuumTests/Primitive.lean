import XuGap.PositiveBoundary
import XuGap.FourGenerators
import Mathlib.Analysis.Calculus.MeanValue

/-! An antiderivative of a positive-frequency character. Uniform Lipschitz control on the closed half-plane avoids energy moment assumptions. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000


def wave (r : ℝ) (z : ℂ) := Complex.exp (z * (r * Complex.I))

def primitive (r : ℝ) (z : ℂ) : ℂ :=
  if r = 0 then z else (wave r z - 1) / (r * Complex.I)

theorem wave_norm {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ upperEdge) :
    ‖wave r z‖ ≤ 1 := by
  rw [wave,Complex.norm_exp,Real.exp_le_one_iff]
  change 0 ≤ z.im at hz
  simp [Complex.mul_re,Complex.mul_im,mul_nonneg hz hr]

theorem primitive_deriv (r : ℝ) (z : ℂ) :
    HasDerivAt (primitive r) (wave r z) z := by
  unfold primitive
  by_cases h : r = 0
  · simpa [h,wave] using hasDerivAt_id' z
  have hn : (r:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
  have d := (((hasDerivAt_id' z).mul_const ((r:ℂ)*Complex.I)).cexp.sub_const
    (1:ℂ)).div_const ((r:ℂ)*Complex.I)
  simpa only [if_neg h,wave,one_mul,mul_div_cancel_right₀ _ hn] using d

theorem primitive_diff {r : ℝ} (hr : 0 ≤ r) {z w : ℂ}
    (hz : z ∈ upperEdge) (hw : w ∈ upperEdge) :
    ‖primitive r w - primitive r z‖ ≤ ‖w - z‖ := by
  have hc : Convex ℝ upperEdge := convex_halfSpace_im_ge 0
  simpa only [one_mul] using hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := primitive r) (fun u _ => (primitive_deriv r u).hasDerivWithinAt)
    (fun _ h => wave_norm hr h) hz hw

theorem primitive_bound {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ upperEdge) :
    ‖primitive r z‖ ≤ ‖z‖ := by
  have h : primitive r 0 = 0 := by simp [primitive,wave]
  simpa only [h,sub_zero] using primitive_diff hr (show (0:ℂ) ∈ upperEdge by simp [upperEdge]) hz

theorem primitive_slope {r : ℝ} (hr : 0 ≤ r) {z w : ℂ}
    (hz : z ∈ upperEdge) (hw : w ∈ upperEdge \ {z}) :
    ‖slope (primitive r) z w‖ ≤ 1 := by
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr
    (sub_ne_zero.mpr (show w ≠ z from hw.2))),mul_one]
  exact primitive_diff hr hz hw.1

#print axioms XuGap.VacuumTests.wave
#print axioms XuGap.VacuumTests.primitive
#print axioms XuGap.VacuumTests.wave_norm
#print axioms XuGap.VacuumTests.primitive_deriv
#print axioms XuGap.VacuumTests.primitive_diff
#print axioms XuGap.VacuumTests.primitive_bound
#print axioms XuGap.VacuumTests.primitive_slope

end XuGap.VacuumTests
