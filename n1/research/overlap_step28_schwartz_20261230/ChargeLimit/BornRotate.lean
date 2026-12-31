import ChargeLimit.BornUnique
import ChargeLimit.Phase

/-! One phase rotates the two charges contragrediently. This is
an actual action on the target structures on a fixed domain. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical LatticeWard
variable {R : QuantumTheory} {q : 𝓢(Points 2,ℂ)} {z y t : ℂ}
variable {A B : Supersymmetry R}

def rotate (A : Supersymmetry R) (t : ℂ) (ht : t * star t = 1) : Supersymmetry R where
  Q α := t • A.Q α
  Qstar α := star t • A.Qstar α
  adjoint α u v := by
    rw [LinearMap.smul_apply,inner_smul_left,starRingEnd_apply,star_star,
      LinearMap.smul_apply,inner_smul_right,A.adjoint]
  algebra α β u v := by
    simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,starRingEnd_apply,
      star_star,← mul_assoc,ht,mul_comm (star t) t,one_mul]
    exact A.algebra α β u v
  algebra_zero α β u v := by
    simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,starRingEnd_apply,
      star_star,← mul_add,A.algebra_zero,mul_zero]
  vacuum α Ω hΩ := by
    simp only [LinearMap.smul_apply,(A.vacuum α Ω hΩ).1,(A.vacuum α Ω hΩ).2,smul_zero,and_self]
  covariant p g α u v h := by
    simp only [LinearMap.smul_apply,map_smul,A.covariant p g α u v h,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  z := t * A.z
  y := t * A.y
  conserved α f df h := by
    simp only [current_scale,← Finset.smul_sum,A.conserved α f df h,smul_zero]
  charge α e he u v := by
    simp only [current_scale,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right]
    exact (A.charge α e he u v).const_mul t
  w := t * A.w
  w_ne := mul_ne_zero (left_ne_zero_of_mul (ht.trans_ne one_ne_zero)) A.w_ne
  transformation α b f g u v h := by
    simp only [LinearMap.smul_apply,inner_smul_right,← mul_sub,A.transformation α b f g u v h]
    cases b <;> simp [mul_assoc]

theorem rotate_phase (A : Supersymmetry R) (t : ℂ) (ht : t * star t = 1) :
    Phase A (rotate A t ht) t := by
  have h := congrArg norm ht
  rw [norm_mul,norm_star,norm_one] at h
  exact ⟨by nlinarith [norm_nonneg t],rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end ChargeLimit.Born
