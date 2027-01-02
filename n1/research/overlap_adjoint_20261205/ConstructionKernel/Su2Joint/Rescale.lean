import Su2Joint.ReverseChain

/-! The mean loss on a retained degree and the exact covariance on all physical fine coordinates, with no admissibility restriction on coarse links. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j))

theorem row_loss (v : Test (Slot (Block.period r j))) :
    len (v ᵥ* (Block.dilation r j U)ᵀ) ≤ (Real.sqrt ((3:ℝ)^j))⁻¹ * len v := by
  rw [dilation_scale,Matrix.transpose_smul,vec_scale,len_smul,norm_inv,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ← hierarchical_real,show Real.sqrt ((3:ℝ)^j) = Real.sqrt 3 ^ j by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity),← pow_mul,Nat.mul_comm j,
        pow_mul,Real.sq_sqrt (by norm_num)]]
  exact mul_le_mul_of_nonneg_left (length_adjoint _ (hierarchical_orthogonal _ _ _) v)
    (by positivity)

theorem degree_loss {k : ℕ} (f : Fin k → Test (Slot (Block.period r j))) :
    (∏ i, len (f i ᵥ* (Block.dilation r j U)ᵀ)) ≤
      ((Real.sqrt ((3:ℝ)^j))⁻¹)^k * ∏ i, len (f i) := by
  apply (Finset.prod_le_prod (fun _ _ => len_nonneg _) (fun i _ => row_loss r j U (f i))).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem dilation_spin :
    Block.dilation r j U * charge = charge * Block.dilation r j U := by
  induction j with
  | zero => simp [Block.dilation,Block.period,refined]
  | succ j ih =>
    erw [Block.dilation,Matrix.mul_assoc,mean_spin,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem back_covariance :
    (1/2:ℂ) • (charge:Op (Block.period r j)) -
      (1/2:ℂ) • ((Block.dilation r j U)ᵀ * charge * Block.dilation r j U) =
    ((1/2:ℂ) • (1:Op (Block.period r j)) -
      (1/(2*3^j):ℂ) • ((hierarchical r j U)ᵀ * hierarchical r j U)) * charge := by
  rw [Matrix.mul_assoc,← dilation_spin,← Matrix.mul_assoc,dilation_scale,Matrix.transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,← pow_mul,
    Nat.mul_comm j,pow_mul,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),
    Matrix.smul_mul,smul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
  push_cast
  simp only [one_div,mul_inv]

theorem pair_matrix (u v : Test (Slot (Block.period r j))) :
    backward r j U (gen u * gen v) =
      gen (u ᵥ* (Block.dilation r j U)ᵀ) * gen (v ᵥ* (Block.dilation r j U)ᵀ) +
      ((u ᵥ* (((1/2:ℂ) • (1:Op (Block.period r j)) -
        (1/(2*3^j):ℂ) • ((hierarchical r j U)ᵀ * hierarchical r j U)) * charge)) ⬝ᵥ v) •
        (1:Bra r.slots) := by
  rw [back_pair,← back_covariance,pullback_matrix,Matrix.transpose_transpose,
    Matrix.vecMul_sub,vec_scale,vec_scale,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    contact_read,inverse_charge]
  rfl

end XuGap.Su2Construction.Joint
end
