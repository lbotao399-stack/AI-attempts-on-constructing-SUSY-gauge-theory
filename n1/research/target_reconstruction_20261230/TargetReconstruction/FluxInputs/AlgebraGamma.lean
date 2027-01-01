import TargetReconstruction.TargetLabels.Ops
import TargetReconstruction.Statements.Root
import TargetReconstruction.Reconstruction.Axioms
import LatticeDag.XiKernel

namespace TargetReconstruction.Flux.Algebra
open Complex Paper Matrix Donor
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

abbrev Rot := Space ≃ₗᵢ[ℝ] Space
abbrev axis (μ : Fin 4) : Space := EuclideanSpace.single μ 1
def wt (μ : Fin 4) : ℂ := if μ = 3 then 1 else -I

/-- The donor rotation transported to the target coordinates acts on quaternions. -/
theorem rotation (A B : SL2) (ha : A.val ∈ unitaryGroup (Fin 2) ℂ)
    (hb : B.val ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ R : Rot, ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ := by
  obtain ⟨R,hR⟩ := LatticeDag.Xi.exists_rotation A B ha hb
  refine ⟨pointEquiv.symm.trans (R.trans pointEquiv), ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := pointEquiv.surjective x
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  change quaternion (point (R y)) = A.val * quaternion (point y) * B.valᵀ
  rw [quaternion_point,quaternion_point,hR,Matrix.mul_neg,Matrix.neg_mul]

/-- A coordinate axis is represented by its weighted Pauli matrix. -/
theorem axis_quat (ν : Fin 4) : quaternion (axis ν) = wt ν • sigma ν := by
  fin_cases ν <;> simp [quaternion,axis,wt,sigma,Fin.sum_univ_three,PiLp.single_apply]

/-- Tracing against a Pauli matrix recovers a weighted coordinate. -/
theorem trace_quat (x : Space) (μ : Fin 4) :
    trace (sigma μ * quaternion x) / 2 = wt μ * x μ := by
  fin_cases μ <;> simp [quaternion,wt,sigma,pauli,Fin.sum_univ_three,trace_fin_two,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring_nf; simp

/-- The Wick weights convert the rotation matrix to the complex Lorentz matrix. -/
theorem wt_rot (A B : SL2) (R : Rot)
    (hr : ∀ x, quaternion (R x) = A.val * quaternion x * B.valᵀ) (μ ν : Fin 4) :
    (R (axis ν) μ : ℂ) * wt ν = wt μ * lor A B μ ν := by
  have e := trace_quat (R (axis ν)) μ
  rw [hr,axis_quat,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    smul_eq_mul,← Matrix.mul_assoc,← Matrix.mul_assoc] at e
  simp only [lor,of_apply]
  generalize trace (sigma μ * A.val * sigma ν * B.valᵀ) = t at *
  have sq (a : Fin 4) : wt a * wt a = metric a := by
    unfold wt metric
    split_ifs <;> simp
  have fourth : wt μ * wt μ * metric μ = 1 := by rw [sq,metric_sq]
  linear_combination -(wt μ * (metric μ : ℂ) * wt ν) * e +
    (wt μ * (metric μ : ℂ) * t / 2) * sq ν - ((R (axis ν) μ : ℂ) * wt ν) * fourth

/-- The adjugate changes the sign of the three spatial Pauli matrices. -/
theorem adj_sigma (μ : Fin 4) : adjugate (sigma μ) = (metric μ : ℂ) • sigma μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [metric,sigma,pauli,adjugate_fin_two]

/-- In the inverse action the Pauli expansion uses rows of the Lorentz matrix. -/
theorem row_sigma (A B : SL2) (μ : Fin 4) :
    (A⁻¹).val * sigma μ * (B⁻¹).valᵀ = ∑ ν, lor A B μ ν • sigma ν := by
  refine (sigma_expand _).trans (Finset.sum_congr rfl fun ν _ => congrArg (· • sigma ν) ?_)
  have tr (M : Matrix (Fin 2) (Fin 2) ℂ) : trace M = trace (adjugate M) := by
    simp [adjugate_fin_two,trace_fin_two,add_comm]
  have inv (X : SL2) : adjugate (X⁻¹).val = X.val := by
    exact congrArg Subtype.val (inv_inv X)
  rw [tr,adjugate_mul_distrib,adjugate_mul_distrib,adjugate_mul_distrib,
    ← adjugate_transpose,inv,inv,adj_sigma,adj_sigma]
  simp only [lor,of_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [trace_mul_comm _ B.valᵀ]
  simp only [Matrix.mul_assoc]
  ring

/-- Adjugation is linear on two by two matrices. -/
theorem adj_sum (c : Fin 4 → ℂ) :
    adjugate (∑ ν, c ν • sigma ν) = ∑ ν, c ν • adjugate (sigma ν) := by
  simp only [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply,Fin.sum_univ_four]

def turned (A B : SL2) (μ : Fin 4) := ∑ ν, lor A B μ ν • diracGamma ν

/-- The gamma matrices intertwine the spin and vector transformations. -/
theorem gamma_spin (A B : SL2) (μ : Fin 4) :
    turned A B μ * spin A B = spin A B * diracGamma μ := by
  have t := row_sigma A B μ
  have u := congrArg adjugate t
  have inv (X : SL2) : adjugate (X⁻¹).val = X.val := by
    exact congrArg Subtype.val (inv_inv X)
  rw [adj_sum,adjugate_mul_distrib,adjugate_mul_distrib,← adjugate_transpose,
    inv,inv,← Matrix.mul_assoc] at u
  have q : turned A B μ = blocks 0 ((A⁻¹).val * sigma μ * (B⁻¹).valᵀ)
      (B.valᵀ * adjugate (sigma μ) * A.val) 0 := by
    unfold turned
    simp_rw [gamma_blocks]
    rw [t,u]
    simp only [Fin.sum_univ_four,blocks_smul,blocks_add,smul_zero,add_zero]
  have ha : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hb : (B⁻¹).valᵀ * B.valᵀ = 1 := by
    rw [← transpose_mul,← val_mul,mul_inv_cancel,val_one,transpose_one]
  rw [q,spin,gamma_blocks,blocks_mul,blocks_mul]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.mul_assoc,ha,hb,Matrix.mul_one]

end
end TargetReconstruction.Flux.Algebra
