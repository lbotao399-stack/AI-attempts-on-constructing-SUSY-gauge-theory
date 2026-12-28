import ChargedBox
import NeutralMode

/-!
# Uniform neutral estimate on the complement of its four constant spinors
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI gammaCLM)
open XuGap.NativeSmoothBandSpin947
variable {n : ℕ} [NeZero n]

theorem flat_spin (n : ℕ) [NeZero n] : spinFree (flatSteps n) := by
  intro i f u
  rw [flatSteps,weighted_spin]

theorem flat_result (u : FlatGrid n) (h : mode 0 u = 0) :
    complementBound (flatSteps n) (6*(n:ℝ)⁻¹^2) u := by
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have e := sum_le_sum (s:=univ) (fun k _ => mode_estimate k u h)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at e
  have a : (∑ k, ∑ i, ‖mode k (laplace (flatSteps n i) u)‖^2) =
      (n:ℝ)^4 * ∑ i, ‖laplace (flatSteps n i) u‖^2 := by
    rw [sum_comm]
    simp only [mode_norm,←mul_sum]
  rw [a,mode_norm,mode_norm] at e
  unfold complementBound
  apply (mul_le_mul_left (show (0:ℝ)<(n:ℝ)^4 by positivity)).mp
  linarith only [e]

theorem flat_size : Module.finrank ℂ Spin = 4 := by
  simp [Spin]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_spin
#print axioms XuGap.MagneticGrid.flat_result
#print axioms XuGap.MagneticGrid.flat_size
