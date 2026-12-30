import OrderedMass.Series
import Mathlib.Analysis.Complex.TaylorSeries

/-! All finite Taylor truncations suffice, including at a circle of convergence. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}
variable {χ : ℂ → ℂ} {C : ℝ}

def coefficient (p : ℂ → ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j p 0

def TaylorBudget (A : ℝ) (p : ℂ → ℂ) : Prop :=
  ∀ d : ℕ, ∑ j ∈ Finset.range d, ‖coefficient p j‖ * 2^j ≤ A

theorem partial_bound (h : TaylorBudget A p) {z : ℂ} (hz : ‖z‖ ≤ 2) (d : ℕ) :
    ‖∑ j ∈ Finset.range d, (j.factorial : ℂ)⁻¹ • (z - 0)^j • iteratedDeriv j p 0‖ ≤ A := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (h d))
  apply Finset.sum_le_sum
  intro j _
  simp only [coefficient, norm_mul, norm_smul, norm_pow, sub_zero]
  rw [mul_comm (‖z‖^j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)

theorem TaylorBudget.interior (h : TaylorBudget A p) (hp : DiffContOnCl ℂ p (ball 0 2))
    (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) : ‖p z‖ ≤ A :=
  le_of_tendsto' (Complex.hasSum_taylorSeries_on_ball hp.differentiableOn hz).tendsto_sum_nat.norm
    (partial_bound h (mem_ball_zero_iff.mp hz).le)

theorem TaylorBudget.bound (h : TaylorBudget A p) (hp : DiffContOnCl ℂ p (ball 0 2))
    (z : ℂ) (hz : z ∈ sphere (0:ℂ) 2) : ‖p z‖ ≤ A := by
  refine le_on_closure (h.interior hp) hp.continuousOn.norm continuousOn_const ?_
  rw [closure_ball (0:ℂ) (by norm_num : (2:ℝ) ≠ 0)]
  exact sphere_subset_closedBall hz

#print axioms OrderedMass.coefficient
#print axioms OrderedMass.TaylorBudget
#print axioms OrderedMass.partial_bound
#print axioms OrderedMass.TaylorBudget.interior
#print axioms OrderedMass.TaylorBudget.bound

end OrderedMass
end
