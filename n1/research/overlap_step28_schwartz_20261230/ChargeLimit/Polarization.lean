import ChargeLimit.WeylForms

/-! One spinor component suffices. For a general complex matrix
there is no Hermiticity assumption when the two test vectors differ.
The two shears recover both off-diagonal entries. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Physical.Frames
open Pauli

lemma mixed_detect {M : Pauli.M}
    (h : ∀ A : Spin, contract (A.val 0) (star (A.val 0)) M = 0) : M = 0 := by
  have hh : M 0 0 = 0 := by simpa [contract,Fin.sum_univ_two] using h 1
  have hk : M 1 1 = 0 := by simpa [contract,Pauli.swap,Fin.sum_univ_two] using h Pauli.swap
  have hd := h (shear 1)
  have hi := h (shear I)
  simp [contract,shear,Fin.sum_univ_two,hh,hk] at hd hi
  have he : M 1 0 = M 0 1 := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination hi
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hh,hk,he] <;> linear_combination hd / 2 - he / 2

lemma same_detect {M : Pauli.M} (hs : M 0 1 = M 1 0)
    (h : ∀ A : Spin, contract (A.val 0) (A.val 0) M = 0) : M = 0 := by
  have hh : M 0 0 = 0 := by simpa [contract,Fin.sum_univ_two] using h 1
  have hk : M 1 1 = 0 := by simpa [contract,Pauli.swap,Fin.sum_univ_two] using h Pauli.swap
  have hd := h (shear 1)
  simp [contract,shear,Fin.sum_univ_two,hh,hk,hs] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hh,hk,hs,hd]

lemma contract_diff (x y : Fin 2 → ℂ) (M N : Pauli.M) (t : ℂ) :
    contract x y (M - t • N) = contract x y M - t * contract x y N := by
  simp only [contract,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {T : QuantumTheory} {W : IsWightman T} {z y : ℂ} {c : conserved T z y}
    {Q S : Charge T} (D : WordDomain W) (p : LimitPair (kin W) c Q S)
include D p

theorem from_mixed {t : ℂ}
    (h : ∀ u v : T.domain, cross Q S u v 0 0 = t * matrixP T u v 0 0) (u v : T.domain) :
    cross Q S u v = t • matrixP T u v := by
  apply sub_eq_zero.mp
  apply mixed_detect
  intro A
  have he := h (undo (kin W) 0 A⁻¹ u) (undo (kin W) 0 A⁻¹ v)
  rw [cross_transform D p A⁻¹,matrixP_transform W A⁻¹,contract_apply,act_undo,act_undo,inv_inv] at he
  rw [contract_diff,he,sub_self]

theorem from_same (h : ∀ u v : T.domain, same Q S u v 0 0 = 0) (u v : T.domain) :
    same Q S u v = 0 := by
  apply same_detect (add_comm _ _)
  intro A
  have he := h (undo (kin W) 0 A⁻¹ u) (undo (kin W) 0 A⁻¹ v)
  rw [same_transform D p A⁻¹,act_undo,act_undo,inv_inv] at he
  exact he

end ChargeLimit.Physical.Frames
