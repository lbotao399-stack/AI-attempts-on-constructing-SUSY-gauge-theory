import FourierPrice

noncomputable section
namespace Overlap.GraphCondition
set_option maxHeartbeats 1000000


open Finset

variable {G W Z ι : Type*}

def sides [Group W] (L R : W) : W ≃ W where
  toFun w := L * w * R
  invFun w := L⁻¹ * w * R⁻¹
  left_inv w := by simp [mul_assoc]
  right_inv w := by simp [mul_assoc]

/-- A short product has one free vertex. Long products can move on both sides. -/
def jointMove (s : G ≃ Z) (l : G → W ≃ W) : G × W ≃ Z × W where
  toFun p := (s p.1, l p.1 p.2)
  invFun p := (s.symm p.1, (l (s.symm p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype W] [Fintype G] [Fintype Z]

theorem endpoint_integral (s : Z → G ≃ Z) (l : G → W ≃ W)
    (K : G → ℝ) (F : W → ℝ) (ν : Z → ℝ) (Y : Z × W → ℝ) :
    (∑ z, ∑ u : G × W, K u.1 * F u.2 * ν z * Y (s z u.1, l u.1 u.2)) =
    ∑ v : Z × W, (∑ z, K ((s z).symm v.1) *
        F ((l ((s z).symm v.1)).symm v.2) * ν z) * Y v := by
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset (Z × W)))]
  refine sum_congr rfl (fun z _ => ?_)
  let f : Z × W → ℝ := fun v => K ((s z).symm v.1) *
    F ((l ((s z).symm v.1)).symm v.2) * ν z * Y v
  simpa only [f, jointMove, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using
    Equiv.sum_comp (jointMove (s z) l) f

variable [Fintype ι] [DecidableEq ι]

theorem recover_coordinate (f : ι → G → ℝ) (w : G → ℝ)
    (h : ∀ i j, ∑ g, w g * f i g * f j g = if i = j then 1 else 0)
    (e : G) (j : ι) :
    (∑ g, (∑ i, f i e * f i g) * w g * f j g) = f j e := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have he (i : ι) :
      (∑ g, f i e * f i g * w g * f j g) = f i e * (if i = j then 1 else 0) := by
    rw [← h i j, mul_sum]
    exact sum_congr rfl fun g _ => by ring
  simp_rw [he]
  simp

theorem recover_sum (f : ι → G → ℝ) (w : G → ℝ)
    (h : ∀ i j, ∑ g, w g * f i g * f j g = if i = j then 1 else 0)
    (e : G) (a : ι → ℝ) :
    (∑ g, (∑ i, f i e * f i g) * w g * (∑ j, a j * f j g)) = ∑ j, a j * f j e := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← recover_coordinate f w h e j, mul_sum]
  exact sum_congr rfl fun g _ => by ring

#print axioms Overlap.GraphCondition.sides
#print axioms Overlap.GraphCondition.jointMove
#print axioms Overlap.GraphCondition.endpoint_integral
#print axioms Overlap.GraphCondition.recover_coordinate
#print axioms Overlap.GraphCondition.recover_sum

end Overlap.GraphCondition
