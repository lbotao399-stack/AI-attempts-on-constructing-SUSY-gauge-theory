import OneTransform

/-!
# Partial Fourier transform at the two unfixed coordinates
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open XuGap.MagneticSpin947 (Spin)
open AddChar

abbrev Box4 (n : ℕ) := Plane n × Plane n
abbrev Layer (n : ℕ) [NeZero n] := Section (Box4 n)

def partialValue (u : Layer n) (x k z l : ZMod n) :=
  oneTransform (fun y => oneTransform (fun t => u ((x,y),(z,t))) l) k

def partialFourier : Layer n →ₗ[ℂ] Layer n where
  toFun v := asSite.symm fun a => partialValue v a.1.1 a.1.2 a.2.1 a.2.2
  map_add' u v := by
    apply PiLp.ext
    rintro ⟨⟨x,k⟩,z,l⟩
    change partialValue (u+v) x k z l = partialValue u x k z l + partialValue v x k z l
    simp only [partialValue,oneTransform,PiLp.add_apply,smul_add,sum_add_distrib]
  map_smul' c u := by
    apply PiLp.ext
    rintro ⟨⟨x,k⟩,z,l⟩
    change partialValue (c • u) x k z l = c • partialValue u x k z l
    simp only [partialValue,PiLp.smul_apply,one_trans_smul]

theorem partial_eval (u : Layer n) (x k z l : ZMod n) :
    partialFourier u ((x,k),(z,l)) = partialValue u x k z l := rfl

theorem partial_spin (f : Spin →L[ℂ] Spin) (u : Layer n) :
    partialFourier (spinOp f u) = spinOp f (partialFourier u) := by
  apply PiLp.ext
  rintro ⟨⟨x,k⟩,z,l⟩
  simp only [partial_eval,id_eq,spinOp_apply,partialValue,one_spin]

theorem norm_box (v : Layer n) :
    ‖v‖^2 = ∑ x, ∑ z, ∑ l, ∑ k, ‖v ((x,k),(z,l))‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,Fintype.sum_prod_type]

theorem partial_norm (u : Layer n) :
    ‖partialFourier u‖^2 = (n:ℝ)^2 * ‖u‖^2 := by
  rw [norm_box,norm_box,sq,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_assoc]
  simp only [partial_eval,partialValue,one_norm,← mul_sum]
  rw [sum_comm]
  simp_rw [one_norm]
  rw [←mul_sum,sum_comm]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.partial_eval
#print axioms XuGap.MagneticGrid.partial_spin
#print axioms XuGap.MagneticGrid.norm_box
#print axioms XuGap.MagneticGrid.partial_norm
