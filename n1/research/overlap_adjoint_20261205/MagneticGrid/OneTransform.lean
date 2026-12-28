import LevelPhase

/-!
# The unnormalized ordinary Fourier transform on one periodic coordinate
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open AddChar
open XuGap.MagneticSpin947 (Spin)

def oneTransform (v : ZMod n → Spin) (k : ZMod n) : Spin :=
  ∑ y, ZMod.stdAddChar (-(k*y)) • v y

theorem transform_shift (v : ZMod n → Spin) (k : ZMod n) :
    oneTransform (fun y => v (y+1)) k = ZMod.stdAddChar k • oneTransform v k := by
  rw [oneTransform,oneTransform,Finset.smul_sum,
    ←Equiv.sum_comp (Equiv.addRight (1:ZMod n)) (fun y =>
      ZMod.stdAddChar k • ZMod.stdAddChar (-(k*y)) • v y)]
  apply sum_congr rfl
  intro y _
  rw [Equiv.coe_addRight,smul_smul,←map_add_eq_mul]
  congr 2
  ring

theorem transform_twist (v : ZMod n → Spin) (k a : ZMod n) :
    oneTransform (fun y => ZMod.stdAddChar (a*y) • v y) k = oneTransform v (k-a) := by
  rw [oneTransform,oneTransform]
  apply sum_congr rfl
  intro y _
  rw [smul_smul,←map_add_eq_mul]
  congr 2
  ring

theorem one_orthogonal (x y : ZMod n) :
    ∑ k, star (ZMod.stdAddChar (-(k*x))) * ZMod.stdAddChar (-(k*y)) =
      if x=y then (n:ℂ) else 0 := by
  simp only [stdChar_star,neg_neg,←map_add_eq_mul,←sub_eq_add_neg,←mul_sub]
  split_ifs with h
  · subst y
    simp [ZMod.card]
  · simp_rw [mul_comm _ (x-y)]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (sub_ne_zero.mpr h))

theorem one_norm (v : ZMod n → Spin) :
    (∑ k, ‖oneTransform v k‖^2) = (n:ℝ) * ∑ y, ‖v y‖^2 := by
  have a : (∑ k, ⟪oneTransform v k, oneTransform v k⟫_ℂ) =
      (n:ℂ) * ∑ y, ⟪v y,v y⟫_ℂ := by
    simp only [oneTransform,sum_inner]
    simp only [inner_sum]
    simp only [inner_smul_left,inner_smul_right,
      starRingEnd_apply,←mul_assoc]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_comm (ZMod.stdAddChar _) (star _),←sum_mul,one_orthogonal,ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
  simp_rw [inner_self_eq_norm_sq_to_K] at a
  apply Complex.ofReal_injective
  push_cast
  exact a

theorem one_trans_smul (v : ZMod n → Spin) (k : ZMod n) (z : ℂ) :
    oneTransform (fun y => z • v y) k = z • oneTransform v k := by
  rw [oneTransform,oneTransform,Finset.smul_sum]
  exact sum_congr rfl (fun y _ => smul_comm _ _ _)

theorem one_spin (f : Spin →L[ℂ] Spin) (v : ZMod n → Spin) (k : ZMod n) :
    oneTransform (fun y => f (v y)) k = f (oneTransform v k) := by
  rw [oneTransform,oneTransform,map_sum]
  simp only [map_smul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.transform_shift
#print axioms XuGap.MagneticGrid.transform_twist
#print axioms XuGap.MagneticGrid.one_orthogonal
#print axioms XuGap.MagneticGrid.one_norm
#print axioms XuGap.MagneticGrid.one_trans_smul
#print axioms XuGap.MagneticGrid.one_spin
