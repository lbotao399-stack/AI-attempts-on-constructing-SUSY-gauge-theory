import XuGap.OriginalIndex

/-!
# Independent evenness in the two kernel chiralities

Multiplication by the invertible matrix C Γ turns each of the two
semidefinite sums of projections into an alternating form. This
proves parity without assuming a representation-index theorem.
-/

noncomputable section
open Matrix Module
namespace XuGap
open ActualFiniteSU2OverlapU01

theorem original_charge_skew (n : ℕ) [NeZero n] :
    (charge (n := n))ᵀ = -charge := by
  rw [tupleSpin_charge,tupleOp_transpose,chargeForm_transpose,map_neg]

theorem charge_chir_skew (n : ℕ) [NeZero n] :
    (charge * chir (n := n))ᵀ = -(charge * chir) := by
  have he : charge * chir = tupleOp n (-spinReal n) := by
    rw [tupleSpin_charge,tupleSpin_chir,← map_mul,chargeForm,neg_mul,Matrix.mul_assoc,
      spinGrade_square,mul_one]
  rw [he,tupleOp_transpose,transpose_neg,spinReal_transpose,map_neg]

theorem charge_chir_cancel {n : ℕ} [NeZero n] (M : Op n) :
    LinearMap.ker (charge * chir * M).mulVecLin = LinearMap.ker M.mulVecLin := by
  have he : chir * chargeᵀ * (charge * chir (n := n)) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (charge (n := n))ᵀ,tuple_charge_orthogonal,
      one_mul,original_chir_square]
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,← mulVec_mulVec]
  constructor
  · intro hv
    have ht := congrArg (fun x => (chir * chargeᵀ) *ᵥ x) hv
    dsimp only at ht
    rw [mulVec_mulVec,he,one_mulVec,mulVec_zero] at ht
    exact ht
  intro hv
  rw [hv,mulVec_zero]

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem charge_chir_sum (h : originalActive r U) :
    charge * chir * ((originalPlanes h).P + (originalPlanes h).Q) =
    charge * chir + charge - actualU1Form r U := by
  have he := sub_eq_iff_eq_add.mp (originalPlanes_sum h)
  rw [he,mul_add,mul_one,← Matrix.mul_assoc,Matrix.mul_assoc charge chir,
    original_chir_square,mul_one,mul_sub,mul_one]
  change charge - actualU1Form r U + charge * chir = _
  abel

theorem charge_chir_complement (h : originalActive r U) :
    charge * chir * ((1-(originalPlanes h).P) + (1-(originalPlanes h).Q)) =
    charge * chir - charge + actualU1Form r U := by
  let T := originalPlanes h
  rw [show (1-T.P) + (1-T.Q) = 1 + 1 - (T.P + T.Q) by abel,
    mul_sub,mul_add,mul_one,charge_chir_sum h]
  abel

theorem minusZero_even (h : originalActive r U) : Even (finrank ℂ (minusZero r U)) := by
  rw [originalPlanes_minus h,← ProjectionPair.low,← charge_chir_cancel]
  apply skew_nullity_even
  · rw [charge_chir_sum h,transpose_sub,transpose_add,charge_chir_skew,
      original_charge_skew,actualU1Form_skew r U h]
    abel
  rw [Fintype.card_congr (slotOrder r.geometry.n),Fintype.card_fin]
  exact slotCount_even _

theorem plusZero_even (h : originalActive r U) : Even (finrank ℂ (plusZero r U)) := by
  rw [originalPlanes_plus h,← ProjectionPair.high,← charge_chir_cancel]
  apply skew_nullity_even
  · rw [charge_chir_complement h,transpose_add,transpose_sub,charge_chir_skew,
      original_charge_skew,actualU1Form_skew r U h]
    abel
  rw [Fintype.card_congr (slotOrder r.geometry.n),Fintype.card_fin]
  exact slotCount_even _

theorem originalIndex_even (h : originalActive r U) : Even (originalIndex r U) := by
  obtain ⟨a,ha⟩ := plusZero_even h
  obtain ⟨b,hb⟩ := minusZero_even h
  refine ⟨(a:ℤ) - b,?_⟩
  rw [originalIndex,ha,hb,Nat.cast_add,Nat.cast_add]
  abel

end XuGap

#print axioms XuGap.original_charge_skew
#print axioms XuGap.charge_chir_skew
#print axioms XuGap.charge_chir_cancel
#print axioms XuGap.charge_chir_sum
#print axioms XuGap.charge_chir_complement
#print axioms XuGap.minusZero_even
#print axioms XuGap.plusZero_even
#print axioms XuGap.originalIndex_even
