import ActualPortPackedPairPhase432
/-! The native PRE Fourier column is the fixed orthogonal rotation
−J of the original X column, after the one common phase.  True
cut membership selects lower annihilation and upper creation. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPackedFourierX432(s:Finset n)(J:Op n)(hJ:J*J= -1)
    (hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)(i:n):
    actualPortNativeFourierOp432 s (J*cutM s) i=
      -(∑j,J i j • actualPortPackedX432 s J j):=by
  unfold actualPortNativeFourierOp432 actualPortPackedX432
  by_cases hi:i∈s
  · rw [if_pos hi]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj':j∈s
    · simp [cutM,Matrix.mul_diagonal,hj']
    · have h0:J i j=0:=hCross i j (by simp [hi,hj'])
      simp [cutM,Matrix.mul_diagonal,hj',h0]
  · rw [if_neg hi]
    have hs:(∑j,J i j • (if j∈s then takeF j else ∑k,J j k•put k))=
        ∑j,J i j • ∑k,J j k•put k:=by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hj':j∈s
      · rw [hCross i j (by simp [hi,hj']),zero_smul,zero_smul]
      · rw [if_neg hj']
    rw [hs]
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_smul,←Matrix.mul_apply,hJ,Matrix.neg_apply,neg_smul]
    simp [Matrix.one_apply,ite_smul]
end
end Paper
#print axioms Paper.actualPortPackedFourierX432
