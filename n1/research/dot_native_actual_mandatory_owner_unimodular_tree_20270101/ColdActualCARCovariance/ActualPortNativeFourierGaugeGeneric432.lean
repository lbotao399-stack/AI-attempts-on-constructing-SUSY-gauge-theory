import ActualPortMarkedHoistCore432
import YM.CF.Fock.Quant
/-! Generic exact gauge action on native Fourier generators. For an
actual one-particle transformation the only demanded algebraic
relation is J A†=Aᵀ J and block preservation; no field or law identified
here. This is used for the separate native SU2 actual specialization. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortNativeTwistPut432(A:UNI n)(i:n):
    twist (quantU A) (put i)=∑ j,A.val j i • put j:=by
  rw [←create_put,twist_create,create_def]
  simp only [basis_act]
theorem actualPortNativeTwistTake432(A:UNI n)(i:n):
    twist (quantU A) (takeF i)=∑ j,star (A.val j i) • takeF j:=by
  rw [←remove_take,twist_remove,remove_def]
  simp only [basis_act]

theorem actualPortNativeFourierGaugeGeneric432(s:Finset n)(J:Op n)(A:UNI n)
    (hCross:∀ i j, ¬(i∈s ↔ j∈s) → A.val i j=0)
    (hJ:J*star A.val=A.valᵀ*J)(i:n):
    twist (quantU A) (actualPortNativeFourierOp432 s J i)=
      ∑j,A.val j i • actualPortNativeFourierOp432 s J j:=by
  unfold actualPortNativeFourierOp432
  by_cases hi:i∈s
  · rw [if_pos hi,map_neg,map_sum]
    simp_rw [twist_scalar,actualPortNativeTwistTake432,Finset.smul_sum,smul_smul]
    have hR:(∑j,A.val j i • (if j∈s then -(∑r,J j r • takeF r) else put j))=
        -(∑j,∑r,(A.val j i*J j r) • takeF r):=by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h:j∈s
      · rw [if_pos h,smul_neg,Finset.smul_sum,neg_inj]
        simp_rw [smul_smul]
      · have hz:=hCross j i (by simp [h,hi])
        simp [hz]
    rw [hR,neg_inj,Finset.sum_comm,show (∑j,∑r,(A.val j i*J j r) • takeF r)=
      ∑r,∑j,(A.val j i*J j r) • takeF r from Finset.sum_comm]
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
#print axioms Paper.actualPortNativeTwistPut432
#print axioms Paper.actualPortNativeTwistTake432
#print axioms Paper.actualPortNativeFourierGaugeGeneric432
