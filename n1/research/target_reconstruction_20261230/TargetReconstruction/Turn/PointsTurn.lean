import TargetReconstruction.Turn.Nodes
import Paper.TargetTests

/-! # The action of a quarter turn on points -/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

private def TurnLabelSlash (y : Space) := ∑ μ : Fin 4, (y μ : ℂ) • gamma μ

/-- The quaternion is the upper right block of the Euclidean Clifford matrix. -/
private lemma TurnLabelBlocks (y : Space) :
    ∃ m, TurnLabelSlash y = blocks 0 (quaternion y) m 0 := by
  let w (k : Fin 4) : ℂ := if k = 3 then 1 else -I
  have e (k : Fin 4) : gamma k = w k • diracGamma k := by
    by_cases hk : k = 3 <;> simp [w,diracGamma,hk,smul_smul]
  unfold TurnLabelSlash
  simp_rw [e,gamma_blocks]
  simp only [Fin.sum_univ_four,blocks_smul,blocks_add,smul_zero,add_zero]
  refine ⟨_, congrArg (fun b => blocks 0 b _ 0) ?_⟩
  simp [quaternion,w,sigma,Fin.sum_univ_three,smul_add,smul_smul,mul_comm]
  simp only [← Complex.coe_smul,smul_smul]
  abel

private lemma TurnLabelClifford {i j : Fin 4} (ne : i ≠ j) (y : Space) :
    TurnLabelSlash y * quarterSpin i j = quarterSpin i j * TurnLabelSlash (quarterPoint i j y) := by
  have sq (k : Fin 4) : gamma k * gamma k = 1 := YM.CF.gammaOne k
  have anti (k l : Fin 4) (h : k ≠ l) : gamma k * gamma l = -(gamma l * gamma k) := YM.CF.gammaSwap k l h
  unfold TurnLabelSlash
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.swap i j) (fun k => quarterSpin i j * ((quarterPoint i j y k : ℂ) • gamma k))]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  by_cases hi : k = i
  · subst k
    simp only [Equiv.swap_apply_left,quarterPoint,WithLp.ofLp_toLp,if_true,quarterSpin,Matrix.mul_smul,Matrix.smul_mul]
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc,sq,Matrix.one_mul,Matrix.mul_assoc,sq,Matrix.mul_one,add_comm]
  by_cases hj : k = j
  · subst k
    have left : gamma j * (gamma i * gamma j) = -gamma i := by
      rw [← Matrix.mul_assoc,anti j i ne.symm,neg_mul,Matrix.mul_assoc,sq,Matrix.mul_one]
    have right : gamma i * gamma j * gamma i = -gamma j := by
      rw [Matrix.mul_assoc,anti j i ne.symm,mul_neg,← Matrix.mul_assoc,sq,Matrix.one_mul]
    simp [quarterPoint,ne,quarterSpin,Matrix.mul_add,Matrix.add_mul,left,right,add_comm]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [quarterPoint,WithLp.ofLp_toLp,if_neg hi,if_neg hj,quarterSpin,Matrix.mul_smul,Matrix.smul_mul]
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc,anti k i hi,neg_mul,Matrix.mul_assoc,anti k j hj,mul_neg,neg_neg,Matrix.mul_assoc]

theorem quarterPoints : QuarterPoints := by
  intro i j ne A B q y
  change blocks (A⁻¹).val 0 0 B.valᵀ = quarterSpin i j at q
  obtain ⟨m,hm⟩ := TurnLabelBlocks y
  obtain ⟨n,hn⟩ := TurnLabelBlocks (quarterPoint i j y)
  have e := TurnLabelClifford ne y
  rw [hm,hn,← q,blocks_mul,blocks_mul] at e
  have b : quaternion y * B.valᵀ = (A⁻¹).val * quaternion (quarterPoint i j y) := by
    ext a b
    simpa [blocks] using congrArg (fun M => M (finSumFinEquiv (n := 2) (Sum.inl a)) (finSumFinEquiv (m := 2) (Sum.inr b))) e
  have inv : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
  rw [Matrix.mul_assoc,b,← Matrix.mul_assoc,inv,Matrix.one_mul]

end
end TargetReconstruction
