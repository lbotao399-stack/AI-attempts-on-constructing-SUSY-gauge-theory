import ActualPortNativeFourierGaugeGeneric432
import YM.CF.Fock.Grade
/-! Cut commuting and paired lower-Fourier intertwiner follow from
the same exact physical unitary block support and pair congruence.
No independent physical basis or cutoff. -/
namespace Paper
open YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortPackedBlockCommute432(s:Finset n)(A:Op n)
    (h:∀i j,¬(i∈s↔j∈s)→A i j=0):Commute A (cutM s):=by
  unfold Commute SemiconjBy cutM
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi:i∈s <;> by_cases hj:j∈s
  · simp [hi,hj]
  · simp [hi,hj,h i j (by simp [hi,hj])]
  · simp [hi,hj,h i j (by simp [hi,hj])]
  · simp [hi,hj]
theorem actualPortPackedBlockTwist432(s:Finset n)(A:UNI n)
    (h:∀i j,¬(i∈s↔j∈s)→A.val i j=0):twist A (cutM s)=cutM s:=by
  rw [twist_formula,(actualPortPackedBlockCommute432 s _ h).eq,mul_assoc,A.property.2,mul_one]
theorem actualPortPackedLowerIntertwiner432(s:Finset n)(A:UNI n)(J K:Op n)
    (hJr:cc J=J)(hKr:cc K=K)(hPair:congrC A J=K)
    (hCross:∀i j,¬(i∈s↔j∈s)→A.val i j=0):
    (J*cutM s)*star A.val=A.valᵀ*(K*cutM s):=by
  have h:=congrArg cc hPair
  have hcc:cc A.valᵀ=star A.val:=rfl
  unfold congrC at hPair
  change cc (A.val*J*A.valᵀ)=cc K at h
  rw [cc_mul,cc_mul,hcc,hJr,hKr] at h
  have hU:A.valᵀ*cc A.val=1:=by
    have hA:=congrArg cc A.property.1
    rw [cc_mul,show cc (star A.val)=A.valᵀ by ext i j;simp [cc],cc_one] at hA
    exact hA
  have hF:J*star A.val=A.valᵀ*K:=by
    calc
      _=(A.valᵀ*cc A.val)*J*star A.val:=by rw [hU,one_mul]
      _=A.valᵀ*(cc A.val*J*star A.val):=by noncomm_ring
      _=_:=by rw [h]
  have hstar:∀i j,¬(i∈s↔j∈s)→(star A.val) i j=0:=by
    intro i j h
    rw [star_apply,hCross j i (by intro he;exact h he.symm),star_zero]
  have hc:Commute (star A.val) (cutM s):=actualPortPackedBlockCommute432 s _ hstar
  rw [mul_assoc,←hc.eq,←mul_assoc,hF,mul_assoc]
end
end Paper
#print axioms Paper.actualPortPackedBlockTwist432
#print axioms Paper.actualPortPackedLowerIntertwiner432
