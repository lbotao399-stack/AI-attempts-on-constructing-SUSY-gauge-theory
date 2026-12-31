import ChargeLimit.CurrentCovariance
import ChargeLimit.Pauli
import ChargeLimit.CompactVectors

/-! A fixed determinant-one rotation exchanges the two upper
components and the two lower components. The pullback convention is
the one used for charge covariance. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Physical.Frames
open Pauli

def Select (A : Spin) (α β : Fin 4) : Prop :=
  ∀ i, spinor A α i = if i = β then 1 else 0

lemma swap_inv : Pauli.swap⁻¹ = (⟨!![0,-1;1,0],by simp [det_fin_two]⟩ : Spin) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pauli.swap,Matrix.mul_apply,Fin.sum_univ_two]

lemma swap_upper : Select Pauli.swap 0 1 := by
  intro i
  unfold spinor
  rw [swap_inv]
  fin_cases i <;> rfl

lemma swap_lower : Select Pauli.swap 2 3 := by
  intro i
  unfold spinor
  rw [swap_inv]
  have h0 : star (0 : ℂ) = 0 := star_zero _
  fin_cases i
  · rfl
  · rfl
  · exact h0
  · exact star_one ℂ

lemma tilt_push (A : Spin) (f : Test) : tilt 0 A (CoreDomain.push 0 A f) = f := by
  ext x
  rw [tilt_eval]
  exact CoreDomain.push_eval 0 A f x

lemma partial_tilt (A : Spin) (f : Test) (μ : Fin 4) :
    partialTest (tilt 0 A f) μ = ∑ ν, row A ν μ • tilt 0 A (partialTest f ν) := by
  have he : (tilt 0 A f : X → ℂ) = (⇑f) ∘ L A := by
    funext x
    rw [tilt_eval,event,zero_add]
    rfl
  have he' : L A (EuclideanSpace.single μ 1) =
      ∑ ν, lorentz A ν μ • (EuclideanSpace.single ν (1:ℝ) : X) := by
    ext i
    rw [L_col]
    simp [Pi.single_apply]
  ext x
  rw [partial_eq,he,fderiv_comp x ((f.smooth 1).differentiable (by simp) _) (L A).differentiableAt,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.fderiv,ContinuousLinearEquiv.coe_coe,he',map_sum]
  simp only [_root_.sum_apply,_root_.smul_apply,tilt_eval,event,zero_add,partial_eq,
    map_smul,Complex.real_smul,row,smul_eq_mul]

variable {T : QuantumTheory}

lemma pull_selected (V : Kinematics T) {A : Spin} {α β : Fin 4} (h : Select A α β)
    (z y : ℂ) (ν : Fin 4) (f : Test) :
    pull V 0 A (T.supercurrent z y ν α f) =
      ∑ μ, row A ν μ • T.supercurrent z y μ β (tilt 0 A f) := by
  rw [pull_current]
  unfold Select at h
  simp only [coefficient_covariance,h]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [expand,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

end ChargeLimit.Physical.Frames
