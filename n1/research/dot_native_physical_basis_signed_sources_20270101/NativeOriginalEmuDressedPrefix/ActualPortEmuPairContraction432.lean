import ActualPortEmuMatterPair432
/-! Exact common-color transporter cancellation for arbitrary ordered
bilinear products in any complex associative algebra. This covers both
matter and conjugate-matter source columns, keeping paths common and
order of the two fermionic factors. -/
namespace Paper
open YM YM.CF YM.CF.SU Matrix Finset
noncomputable section
set_option maxHeartbeats 700000
variable {A:Type*}[Ring A][Algebra ℂ A]

theorem actualPortEmuPairContraction432(M F:Op Slot)(h:M*F*Mᵀ=F)(X Y:Slot→A):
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
    _=_:=by simp_rw [actualPortEmuColorCoeff432 M F h]

theorem actualPortEmuMatterPairContraction432(g:E)(u:Ket Aux)(X Y:Slot→A):
    (∑ a,∑ b,Pair.fullM u a b • ((∑ i,(matter g).val i a•X i)*(∑ j,(matter g).val j b•Y j)))=
      ∑ i,∑ j,Pair.fullM u i j • (X i*Y j):=
  actualPortEmuPairContraction432 _ _ (actualPortEmuFullPairInvariant432 g u) X Y

theorem actualPortEmuMatterConjugatePairContraction432(g:E)(u:Ket Aux)(X Y:Slot→A):
    (∑ a,∑ b,Pair.fullM u a b • ((∑ i,star ((matter g).val i a)•X i)*
      (∑ j,star ((matter g).val j b)•Y j)))=
      ∑ i,∑ j,Pair.fullM u i j • (X i*Y j):=
  actualPortEmuPairContraction432 _ _ (actualPortEmuFullPairConjugateInvariant432 g u) X Y
end
end Paper
#print axioms Paper.actualPortEmuPairContraction432
#print axioms Paper.actualPortEmuMatterPairContraction432
#print axioms Paper.actualPortEmuMatterConjugatePairContraction432
