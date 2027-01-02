import ActualOldOrdinaryGramSparseL2Operator432
import ActualOldOrdinaryCellFineBandAlias432
/-! Dimension-free full alias block operator price from genuine
4-spin projection entries. Sum over alias blocks in squared norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1800000
theorem actualOldOrdinaryGramSpinOperator432(P:Matrix (Fin 4) (Fin 4) ℂ)(B:ℝ)
    (hB:0≤B)(h:∀i j,‖P i j‖≤B):‖P‖≤4*B:=by
  apply actualOldOrdinaryGramOperatorFromVec432 _ _ (by positivity)
  intro x
  let T:=actualOldOrdinaryGramL2Vec432 x
  have hr(i:Fin 4):‖(P*ᵥ x) i‖≤2*B*T:=by
    rw [Matrix.mulVec,dotProduct]
    calc
      _≤∑j:Fin 4,‖P i j*x j‖:=norm_sum_le _ _
      _≤∑j:Fin 4,B*‖x j‖:=by
        apply Finset.sum_le_sum;intro j _;rw [norm_mul];exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
      _≤_:=by
        rw [←Finset.mul_sum]
        have hs:=Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ:Finset (Fin 4)) (fun _=>1) (fun j=>‖x j‖)
        have hh:(∑j:Fin 4,‖x j‖)≤2*T:=by
          have h4:Real.sqrt 4=2:=by norm_num
          simpa [T,actualOldOrdinaryGramL2VecSqrt432,h4] using hs
        nlinarith [mul_le_mul_of_nonneg_left hh hB]
  have hsq:actualOldOrdinaryGramL2Vec432 (P*ᵥ x)^2≤(4*B*T)^2:=by
    rw [actualOldOrdinaryGramL2VecSq432]
    calc
      _≤∑i:Fin 4,(2*B*T)^2:=Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hr i) 2
      _=_:=by simp;ring
  exact (by nlinarith [actualOldOrdinaryGramL2VecNonneg432 (P*ᵥ x),
      mul_nonneg (show 0≤4*B by positivity) (actualOldOrdinaryGramL2VecNonneg432 x)] :
    actualOldOrdinaryGramL2Vec432 (P*ᵥ x)≤4*B*T)
theorem actualOldOrdinaryGramAliasBandOperator432(L:ℕ)(P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)(B:ℝ)
    (hB:0≤B)(h:∀l,‖P l‖≤B):‖actualOldOrdinaryCellAliasBandDiagonal432 L P‖≤B:=by
  apply actualOldOrdinaryGramOperatorFromVec432 _ _ hB
  intro x
  let W:=actualOldOrdinaryCellAliasBandDiagonal432 L P*ᵥ x
  have he:W=fun r=> (P r.1*ᵥ(fun i=>x (r.1,i))) r.2:=by
    funext r
    unfold W actualOldOrdinaryCellAliasBandDiagonal432 Matrix.mulVec dotProduct
    rw [Fintype.sum_prod_type,Finset.sum_eq_single r.1]
    · simp
    · intro l _ hl;simp [Ne.symm hl]
    · simp
  have hs:actualOldOrdinaryGramL2Vec432 W^2≤(B*actualOldOrdinaryGramL2Vec432 x)^2:=by
    rw [he,actualOldOrdinaryGramL2ProdSq432,mul_pow,actualOldOrdinaryGramL2ProdSq432,Finset.mul_sum]
    apply Finset.sum_le_sum;intro l _
    rw [←mul_pow]
    apply pow_le_pow_left₀ (actualOldOrdinaryGramL2VecNonneg432 _)
    exact (actualOldOrdinaryGramL2MulVec432 (P l) (fun i=>x (l,i))).trans
      (mul_le_mul_of_nonneg_right (h l) (actualOldOrdinaryGramL2VecNonneg432 _))
  exact (by nlinarith [actualOldOrdinaryGramL2VecNonneg432 W,mul_nonneg hB (actualOldOrdinaryGramL2VecNonneg432 x)] :
    actualOldOrdinaryGramL2Vec432 W≤B*actualOldOrdinaryGramL2Vec432 x)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramSpinOperator432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasBandOperator432
