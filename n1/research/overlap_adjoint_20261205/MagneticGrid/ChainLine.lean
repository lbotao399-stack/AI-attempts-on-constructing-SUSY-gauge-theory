import ChainRatio
import PairedGrid

/-!
# Adjoint lower estimate in the counting norm
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι : Type} [Fintype ι] {L : ℕ} [NeZero L]

abbrev Line (ι : Type) := EuclideanSpace ℂ ι

def shiftBack (p : Equiv.Perm ι) (r : ι → ℝ) : Line ι →ₗ[ℂ] Line ι where
  toFun v := asSite.symm (fun i => v (p.symm i) - (r i : ℂ) * v i)
  map_add' u v := by
    apply PiLp.ext
    intro i
    change (u+v) (p.symm i) - (r i : ℂ)*(u+v) i =
      (u (p.symm i) - (r i:ℂ)*u i) + (v (p.symm i) - (r i:ℂ)*v i)
    simp only [PiLp.add_apply]
    ring
  map_smul' c v := by
    apply PiLp.ext
    intro i
    change (c • v) (p.symm i) - (r i : ℂ)*(c • v) i =
      c * (v (p.symm i) - (r i : ℂ) * v i)
    simp only [PiLp.smul_apply,smul_eq_mul]
    ring

def shiftFront (p : Equiv.Perm ι) (r : ι → ℝ) : Line ι →ₗ[ℂ] Line ι :=
  shiftBack p.symm r

theorem back_eval (p : Equiv.Perm ι) (r : ι → ℝ) (v : Line ι) (i : ι) :
    shiftBack p r v i = v (p.symm i) - (r i : ℂ)*v i := rfl

theorem front_eval (p : Equiv.Perm ι) (r : ι → ℝ) (v : Line ι) (i : ι) :
    shiftFront p r v i = v (p i) - (r i : ℂ)*v i := rfl

theorem back_inner (p : Equiv.Perm ι) (r : ι → ℝ) (v w : Line ι) :
    ⟪shiftBack p r v,w⟫_ℂ = ⟪v,shiftFront p r w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [back_eval,front_eval,inner_sub_left,inner_sub_right,sum_sub_distrib]
  congr 1
  · rw [← Equiv.sum_comp p (fun i => ⟪v (p.symm i),w i⟫_ℂ)]
    apply sum_congr rfl
    intro i _
    exact congrArg (fun x => ⟪v x, w (p i)⟫_ℂ) (p.symm_apply_apply i)
  · apply sum_congr rfl
    intro i _
    simp only [RCLike.inner_apply',Complex.star_def,map_mul,Complex.conj_ofReal]
    ring

theorem back_point (v w : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ‖v‖^2 + r^2*‖w‖^2 - r*‖w‖^2 - r*‖v‖^2 ≤ ‖v - (r:ℂ)*w‖^2 := by
  have t := abs_norm_sub_norm_le v ((r:ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at t
  have a := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at a
  nlinarith only [a,mul_nonneg hr (sq_nonneg (‖v‖-‖w‖))]

theorem back_square (p : Equiv.Perm ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (v : Line ι) :
    (∑ i, (1+r i^2-r i-r (p i))*‖v i‖^2) ≤ ‖shiftBack p r v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [back_eval]
  have e := sum_le_sum (s:=univ) (fun i _ => back_point (v (p.symm i)) (v i) (r i) (hr i))
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,Equiv.sum_comp p.symm (fun i => ‖v i‖^2),
    ← Equiv.sum_comp p (fun i => r i*‖v (p.symm i)‖^2)] at e
  have h : (∑ x, r (p x)*‖v (p.symm (p x))‖^2) = ∑ x, r (p x)*‖v x‖^2 := by
    apply sum_congr rfl
    intro x _
    exact congrArg (fun y => r (p x)*‖v y‖^2) (p.symm_apply_apply x)
  rw [h] at e
  simp only [sub_mul,add_mul,one_mul,sum_sub_distrib,sum_add_distrib]
  exact e

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.back_eval
#print axioms XuGap.MagneticGrid.front_eval
#print axioms XuGap.MagneticGrid.back_inner
#print axioms XuGap.MagneticGrid.back_point
#print axioms XuGap.MagneticGrid.back_square
