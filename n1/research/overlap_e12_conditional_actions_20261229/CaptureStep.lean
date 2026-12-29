import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000


open Finset
open scoped InnerProductSpace
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A covariance filter step, normalized to total squared row mass at most one. -/
def frameStep (z : ι → E) : E →ₗ[ℝ] E where
  toFun x := x - ∑ i, ⟪z i,x⟫_ℝ • z i
  map_add' x y := by
    simp only [inner_add_right,add_smul,sum_add_distrib]
    abel
  map_smul' a x := by
    simp only [real_inner_smul_right,mul_smul,RingHom.id_apply,smul_sub,smul_sum]

theorem step_self (z : ι → E) (x y : E) :
    ⟪frameStep z x,y⟫_ℝ = ⟪x,frameStep z y⟫_ℝ := by
  change ⟪x - ∑ i, ⟪z i,x⟫_ℝ • z i,y⟫_ℝ = ⟪x,y - ∑ i, ⟪z i,y⟫_ℝ • z i⟫_ℝ
  rw [inner_sub_left,inner_sub_right,sum_inner,inner_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (z i),mul_comm]

theorem frame_sum (z : ι → E) (a : ι → ℝ)
    (budget : ∑ i, ‖z i‖^2 ≤ 1) :
    ‖∑ i, a i • z i‖^2 ≤ ∑ i, a i ^ 2 := by
  have h := norm_sum_le (s:=univ) (fun i => a i • z i)
  simp only [norm_smul,Real.norm_eq_abs] at h
  have u := sum_mul_sq_le_sq_mul_sq univ (fun i => |a i|) (fun i => ‖z i‖)
  simp only [sq_abs] at u
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (u.trans
    (mul_le_of_le_one_right (by positivity) budget))

def capturedEnergy (T : E →ₗ[ℝ] E) (x : E) : ℝ := ‖x‖^2-⟪T x,x⟫_ℝ

theorem energy_eq (z : ι → E) (x : E) :
    capturedEnergy (frameStep z) x = ∑ i, ⟪z i,x⟫_ℝ^2 := by
  change ‖x‖^2 - ⟪x - ∑ i, ⟪z i,x⟫_ℝ • z i,x⟫_ℝ = _
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sum_inner]
  simp only [real_inner_smul_left,←sq]
  ring

theorem frame_drop (z : ι → E) (budget : ∑ i, ‖z i‖^2 ≤ 1) (x : E) :
    0 ≤ capturedEnergy (frameStep z) x ∧ ‖frameStep z x‖^2 ≤ ⟪frameStep z x,x⟫_ℝ := by
  let b := ∑ i, ⟪z i,x⟫_ℝ • z i
  have h : ‖b‖^2 ≤ ∑ i, ⟪z i,x⟫_ℝ^2 := frame_sum z _ budget
  have e : frameStep z x = x-b := rfl
  have k := energy_eq z x
  unfold capturedEnergy at k
  rw [e, inner_sub_left,real_inner_self_eq_norm_sq] at k
  refine ⟨by rw [energy_eq]; positivity,?_⟩
  rw [e,←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_sub_left,real_inner_self_eq_norm_sq b,real_inner_comm b x]
  linarith

theorem decreasing (T : E →ₗ[ℝ] E)
    (self : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪T x,x⟫_ℝ) (x : E) :
    capturedEnergy T (T x) ≤ capturedEnergy T x := by
  have p := pos (x-T x)
  have q := real_inner_self_nonneg (x:=x-T x)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,self (T x) x,
    real_inner_self_eq_norm_sq] at p
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (T x) x,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at q
  unfold capturedEnergy
  linarith

#print axioms Overlap.Conditional.frameStep
#print axioms Overlap.Conditional.step_self
#print axioms Overlap.Conditional.frame_sum
#print axioms Overlap.Conditional.capturedEnergy
#print axioms Overlap.Conditional.energy_eq
#print axioms Overlap.Conditional.frame_drop
#print axioms Overlap.Conditional.decreasing

end Overlap.Conditional
