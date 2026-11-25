-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open Filter Set
open scoped Topology

/-- The trace weight sends the degree-three remainder with half-degree loss to zero. -/
theorem trace_weighted_product {f g : ℝ → ℂ} (A z : ℂ)
    (limit : Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) • g r) (𝓝[>] 0) (𝓝 z))
    (error : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖f r-g r*A‖ ≤ (1+‖A‖)*r^(-4-(1:ℝ)/2)) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log (r⁻¹))^2) • f r) (𝓝[>] 0) (𝓝 (z*A)) := by
  let W (r : ℝ) := r^8 * (Real.log (r⁻¹))^2
  have small : Tendsto (fun r : ℝ => |W r| * r^(-4-(1:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (tendsto_log_mul_rpow_nhdsGT_zero (r:=(7:ℝ)/4) (by norm_num)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with r hr
    have pos : 0 < r := hr
    have expo : (r ^ ((7:ℝ)/4)) ^ (2:ℕ) = r ^ (8:ℕ) * r ^ (-4-(1:ℝ)/2) := by
      rw [← Real.rpow_natCast (r^((7:ℝ)/4)) 2,← Real.rpow_mul pos.le,
        ← Real.rpow_natCast r 8,← Real.rpow_add pos]
      norm_num
    dsimp only [W]
    rw [abs_of_nonneg (by positivity),Real.log_inv,mul_pow,expo]
    ring
  apply (limit.mul_const A).congr_dist
  have major := small.const_mul (1+‖A‖)
  rw [mul_zero] at major
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ major
  filter_upwards [error] with r bound
  change dist ((W r • g r)*A) (W r • f r) ≤ (1+‖A‖) * (|W r| * r^(-4-(1:ℝ)/2))
  rw [dist_comm,dist_eq_norm,smul_mul_assoc,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_eq (by ring)

end OctoberRecovery
#print axioms OctoberRecovery.trace_weighted_product
