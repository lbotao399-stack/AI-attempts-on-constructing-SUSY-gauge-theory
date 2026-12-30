import TwistedVacuum.Generator

/-! A quadratic correction is allowed in the product formula. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def corrected (B C : A) (n : ℕ) : A :=
  1 + (n : ℝ)⁻¹ • (B + (n : ℝ)⁻¹ • C)

theorem corrected_limit (B C : A) :
    Tendsto (fun n => corrected B C n ^ n) atTop (𝓝 (NormedSpace.exp ℝ B)) := by
  apply generated
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => B + (n : ℝ)⁻¹ • C) atTop (𝓝 B) := by
    simpa only [zero_smul,add_zero] using (ht.smul_const C).const_add B
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [speed,corrected,add_sub_cancel_left,smul_smul,mul_inv_cancel₀
    (show (n : ℝ) ≠ 0 by positivity),one_smul]

#print axioms TwistedVacuum.corrected
#print axioms TwistedVacuum.corrected_limit

end TwistedVacuum
end
