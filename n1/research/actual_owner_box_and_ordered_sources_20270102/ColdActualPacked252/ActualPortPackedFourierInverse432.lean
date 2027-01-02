import ActualPortPackedFourierX432
/-! Same native Fourier and packed X columns are inverse-fixed by
J^2=-1, not fitted independently. Arbitrary ordered marked polynomial
identification may use this coefficient substitution. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 650000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPackedFourierInverse432(s:Finset n)(J:Op n)(hJ:J*J= -1)
    (hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)(i:n):
    (∑j,J i j • actualPortNativeFourierOp432 s (J*cutM s) j)=actualPortPackedX432 s J i:=by
  simp_rw [actualPortPackedFourierX432 s J hJ hCross,smul_neg,Finset.sum_neg_distrib,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,←Matrix.mul_apply,hJ,Matrix.neg_apply,neg_smul]
  simp [Matrix.one_apply,ite_smul]
end
end Paper
#print axioms Paper.actualPortPackedFourierInverse432
