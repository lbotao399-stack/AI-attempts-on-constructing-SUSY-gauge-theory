import ActualPortNativeFourierGaugeGeneric432
import YM.CF.Fock.Compressed
/-! Exact common phase for the original packed pair convention J_source=-J
versus native positive J. Both the filled ket and reference transform by
one unitary quantization. The source mass X transforms by -i, giving the
correct mass sign without an arbitrary configuration or word phase. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]

def actualPortPackedPhase432 : UNI n:=
  ⟨Complex.I • (1:Op n),by
    have hi:Complex.I*star Complex.I=1:=by
      change Complex.I*(starRingEnd ℂ) Complex.I=1
      rw [Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg]
    have hj:star Complex.I*Complex.I=1:=by rw [mul_comm,hi]
    constructor <;> simp only [star_smul,star_one,Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc,smul_smul,one_mul,hi,hj,one_smul]⟩

theorem actualPortPackedPhaseTwist432(P:Op n):
    twist (actualPortPackedPhase432 (n:=n)) P=P:=by
  rw [twist_formula]
  change (Complex.I • (1:Op n))*P*star (Complex.I • (1:Op n))=P
  simp only [star_smul,star_one,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    one_mul,mul_one,smul_smul]
  have hi:Complex.I*star Complex.I=1:=by
    change Complex.I*(starRingEnd ℂ) Complex.I=1
    rw [Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg]
  rw [mul_comm (star Complex.I) Complex.I,hi,one_smul]

theorem actualPortPackedPhasePair432(J:Op n):
    congrC (actualPortPackedPhase432 (n:=n)) (-J)=J:=by
  unfold congrC
  change (Complex.I • (1:Op n))*(-J)*(Complex.I • (1:Op n))ᵀ=J
  simp only [transpose_smul,transpose_one,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    one_mul,mul_one,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

theorem actualPortPackedPhaseFilled432(P J:Op n):
    acts (quantU (actualPortPackedPhase432 (n:=n))).val (filled P (-J))=filled P J:=by
  rw [←filled_twist,actualPortPackedPhaseTwist432,actualPortPackedPhasePair432]

theorem actualPortPackedPhasePut432(i:n):
    twist (quantU (actualPortPackedPhase432 (n:=n))) (put i)=Complex.I • put i:=by
  rw [actualPortNativeTwistPut432]
  simp [actualPortPackedPhase432,Matrix.smul_apply,Matrix.one_apply,ite_smul]

theorem actualPortPackedPhaseTake432(i:n):
    twist (quantU (actualPortPackedPhase432 (n:=n))) (takeF i)=(-Complex.I) • takeF i:=by
  rw [actualPortNativeTwistTake432]
  change (∑ j,star ((Complex.I • (1:Op n)) j i) • takeF j)=_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.smul_apply,Matrix.one_apply,Complex.conj_I]
  · intro j hj hne
    simp [Matrix.smul_apply,Matrix.one_apply,hne]
  · simp

def actualPortPackedX432(s:Finset n)(J:Op n)(i:n):FC n:=
  if i∈s then takeF i else ∑j,J i j • put j

theorem actualPortPackedPhaseX432(s:Finset n)(J:Op n)(i:n):
    twist (quantU (actualPortPackedPhase432 (n:=n))) (actualPortPackedX432 s (-J) i)=
      (-Complex.I) • actualPortPackedX432 s J i:=by
  unfold actualPortPackedX432
  by_cases hi:i∈s
  · rw [if_pos hi,if_pos hi,actualPortPackedPhaseTake432]
  · rw [if_neg hi,if_neg hi,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [twist_scalar,actualPortPackedPhasePut432,Matrix.neg_apply,smul_smul,smul_smul]
    congr 1
    ring

end
end Paper
#print axioms Paper.actualPortPackedPhaseTwist432
#print axioms Paper.actualPortPackedPhasePair432
#print axioms Paper.actualPortPackedPhaseFilled432
#print axioms Paper.actualPortPackedPhaseX432
