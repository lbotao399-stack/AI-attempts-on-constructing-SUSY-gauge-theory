import ActualPortPackedFourierX432
import ActualPortPackedMassPhase432
/-! Exact finite coefficient conjugation of the native Fourier quadratic,
preserving every ordered noncommuting factor. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n]
variable {A:Type*}[Ring A][Algebra ℂ A]
theorem actualPortPackedPairContraction432(M F:Op n)(h:M*F*Mᵀ=F)(X Y:n→A):
    (∑ a,∑ b,F a b • ((∑ i,M i a•X i)*(∑ j,M j b•Y j)))=
      ∑ i,∑ j,F i j • (X i*Y j):=by
  calc
    _=∑ a,∑ b,∑ i,∑ j,(M i a*F a b*M j b) • (X i*Y j):=by
      simp_rw [sum_mul,mul_sum,Finset.smul_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      congr 1
      ring
    _=∑ a,∑ i,∑ b,∑ j,(M i a*F a b*M j b) • (X i*Y j):=by
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
    _=∑ i,∑ a,∑ b,∑ j,(M i a*F a b*M j b) • (X i*Y j):=by rw [sum_comm]
    _=∑ i,∑ a,∑ j,∑ b,(M i a*F a b*M j b) • (X i*Y j):=by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
    _=∑ i,∑ j,∑ a,∑ b,(M i a*F a b*M j b) • (X i*Y j):=by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _=∑ i,∑ j,(∑ a,∑ b,M i a*F a b*M j b) • (X i*Y j):=by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp_rw [←Finset.sum_smul]
    _=_:=by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      congr 1
      have hh:=congrFun (congrFun h i) j
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul] at hh
      rw [Finset.sum_comm] at hh
      simpa only [mul_assoc] using hh


theorem actualPortPackedMassFourier432(s:Finset n)(J C:Op n)
    (hJ:J*J= -1)(hCross:∀i j,¬(i∈s↔j∈s)→J i j=0)(hC:Jᵀ*C*J=C):
    twist (quantU (actualPortPackedPhase432 (n:=n))) (actualPortPackedMassB432 s (-J) C)=
      (1/2:ℂ) • ∑i,∑j,C i j •
        (actualPortNativeFourierOp432 s (J*cutM s) i*
          actualPortNativeFourierOp432 s (J*cutM s) j):=by
  rw [actualPortPackedMassPhase432]
  simp_rw [actualPortPackedFourierX432 s J hJ hCross,neg_mul_neg]
  have hc:Jᵀ*C*(Jᵀ)ᵀ=C:=by rw [transpose_transpose,hC]
  have hh:=actualPortPackedPairContraction432 Jᵀ C hc
    (actualPortPackedX432 s J) (actualPortPackedX432 s J)
  exact congrArg (fun z:FC n=>(1/2:ℂ)•z) hh.symm
end
end Paper
#print axioms Paper.actualPortPackedMassFourier432
