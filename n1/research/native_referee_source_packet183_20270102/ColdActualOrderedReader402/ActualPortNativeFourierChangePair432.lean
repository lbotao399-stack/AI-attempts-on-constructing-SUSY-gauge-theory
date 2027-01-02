import ActualPortNativeFourierGaugeGeneric432
/-! Same unitary change of native Fock basis, allowing the paired
charge matrix to change by the actual unitary congruence. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortNativeFourierChangePair432(s:Finset n)(J K:Op n)(A:UNI n)
    (hCross:∀ i j, ¬(i∈s ↔ j∈s) → A.val i j=0)
    (hJ:J*star A.val=A.valᵀ*K)(i:n):
    twist (quantU A) (actualPortNativeFourierOp432 s J i)=
      ∑j,A.val j i • actualPortNativeFourierOp432 s K j:=by
  unfold actualPortNativeFourierOp432
  by_cases hi:i∈s
  · rw [if_pos hi,map_neg,map_sum]
    simp_rw [twist_scalar,actualPortNativeTwistTake432,Finset.smul_sum,smul_smul]
    have hR:(∑j,A.val j i • (if j∈s then -(∑r,K j r • takeF r) else put j))=
        -(∑j,∑r,(A.val j i*K j r) • takeF r):=by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h:j∈s
      · rw [if_pos h,smul_neg,Finset.smul_sum,neg_inj]
        simp_rw [smul_smul]
      · have hz:=hCross j i (by simp [h,hi])
        simp [hz]
    rw [hR,neg_inj,Finset.sum_comm,show (∑j,∑r,(A.val j i*K j r) • takeF r)=
      ∑r,∑j,(A.val j i*K j r) • takeF r from Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    rw [←Finset.sum_smul,←Finset.sum_smul]
    congr 1
    have h:=congrArg (fun M:Op n=>M i r) hJ
    simpa only [Matrix.mul_apply,Matrix.star_apply,Matrix.transpose_apply] using h
  · rw [if_neg hi,actualPortNativeTwistPut432]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:j∈s
    · have hz:=hCross j i (by simp [h,hi])
      simp [hz]
    · rw [if_neg h]
end
end Paper
#print axioms Paper.actualPortNativeFourierChangePair432
