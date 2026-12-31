import TargetReconstruction.Current.TensorPair

/-!
# The variation of the supercurrent transforms like a tensor under the right angles
-/

namespace TargetReconstruction.Current.Tensor
open Matrix Complex Paper Cone Cone.Turn Rotation.Split
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

open Words Variation
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
    {j : (Field → ℂ) →ₗ[ℂ] V} {G : Points V} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y : ℂ}


abbrev SpinMat := Matrix (Fin 2) (Fin 2) ℂ

def contract (M : SpinMat) (X : Fin 2 → Fin 2 → V) := ∑ a, ∑ b, M b a • X a b

/-- Move the two spin sums onto the coefficient matrix in the contraction. -/
lemma contract_mul (A B M : SpinMat) (X : Fin 2 → Fin 2 → V) :
    contract M (fun α β => ∑ a, ∑ b, (A α a * B β b) • X a b) =
    contract (Bᵀ * M * A) X := by
  simp only [contract,Matrix.mul_apply,transpose_apply,Finset.sum_mul,
    Finset.sum_smul,Finset.smul_sum,smul_smul]
  conv_lhs =>
    arg 2; ext α
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    arg 2; ext α
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [mul_comm,mul_left_comm]

lemma contract_scale (c : ℂ) (M : SpinMat) (X : Fin 2 → Fin 2 → V) :
    contract (c • M) X = c • contract M X := by
  simp only [contract,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

/-- The original normalization splits into the current weight and the reciprocal Pauli weight. -/
lemma asContract (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → Module.End ℂ V)
    (z y : ℂ) (i l : Fin 4) :
    variationTensor o j δ z y i l =
    (1/8 : ℂ) • contract ((1 / wt l) • sigma l) (pair o j δ z y i) := by
  rw [contract_scale]
  simp only [variationTensor,contract,pair,map_smul,← smul_add,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (wt i / (8 * wt l) * sigma l b a) • _ = _
  congr 1
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,one_mul,mul_comm,mul_assoc,mul_left_comm]

variable (F : Basis)

/-- The two spin contractions give the signs of the two image axes. -/
lemma rotateTensor (E : RightAngles o G) (t : TargetLabels o o' j) (hd : Derives G d)
    (f : ∀ α, Flows o G d (J j z y α) (δ α)) (i l : Fin 4) :
    Same G (o.rot F.g (variationTensor o j δ z y (F.π i) (F.π l)))
      (((F.s i * F.s l : ℝ) : ℂ) • variationTensor o j δ z y i l) := by
  let M := (1 / wt (F.π l)) • sigma (F.π l)
  let X := pair o j δ z y i
  let Y := fun α β => ∑ a, ∑ b, ((F.g.1⁻¹).val α a * (F.g.2⁻¹).val β b) • X a b
  have h : Same G (o.rot F.g (contract M (pair o j δ z y (F.π i))))
      ((F.s i : ℂ) • contract M Y) := by
    unfold contract
    simp only [map_sum,map_smul,Finset.smul_sum]
    refine sumSame fun α => sumSame fun β => ?_
    rw [smul_comm (F.s i : ℂ)]
    exact scale (pairRot F E t hd f i α β) _
  unfold M Y at h
  rw [contract_mul,dual,contract_scale] at h
  rw [asContract,asContract,map_smul,contract_scale]
  simpa only [X,contract_scale,smul_smul,ofReal_mul,div_eq_mul_inv,one_mul,mul_assoc,mul_comm,mul_left_comm]
    using scale h (1/8)

end
end TargetReconstruction.Current.Tensor

namespace TargetReconstruction.Current
open Tensor

/-- The variation of the supercurrent transforms as a Euclidean tensor under right angles. -/
theorem tensorNode : TensorNode := by
  intro V _ _ o o' j d δ z y G E t hd f A B R a h μ ν
  obtain ⟨F,hg,hr⟩ := asFrame a h
  obtain ⟨i,rfl⟩ := F.π.surjective μ
  obtain ⟨l,rfl⟩ := F.π.surjective ν
  rw [← hg,← hr]
  simpa only [Cone.Words.Same,Rotation.Split.Frame.mat,Equiv.apply_eq_iff_eq,ite_mul,mul_ite,
    zero_mul,mul_zero,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const_zero] using
    rotateTensor F E t hd (δ := δ) (z := z) (y := y) f i l

end TargetReconstruction.Current
