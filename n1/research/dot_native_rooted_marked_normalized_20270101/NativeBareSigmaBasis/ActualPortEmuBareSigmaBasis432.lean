import ActualPortEmuSigmaInverse432
/-! Explicit inverse change of basis for target sigma generators versus
old unsigned-reader bare sources. A lower target generator at j is the
ordered linear sum -J_ij times old lower source i. Since the actual J is
site-local, this is an explicit local spin/color rotation. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 800000

def actualPortSigmaBareBasis432(s:Finset n)(J:Op n)(i:n):n→ℂ:=
  if i∈s then actualPortMarkedLowerReaderSource432 J (basisKet i)
  else actualPortMarkedUpperReaderSource432 (basisKet i)

theorem actualPortSigmaBareLower432(s:Finset n)(J:Op n)(i:n)(hi:i∈s)(q:n):
    actualPortSigmaBareBasis432 s J i q=J q i:=by
  simp [actualPortSigmaBareBasis432,hi,actualPortMarkedLowerReaderSource432,basis_apply,mul_ite]

theorem actualPortSigmaBareUpper432(s:Finset n)(J:Op n)(i:n)(hi:i∉s):
    actualPortSigmaBareBasis432 s J i=Pi.single i 1:=by
  funext q
  simp [actualPortSigmaBareBasis432,hi,actualPortMarkedUpperReaderSource432,basis_apply,Pi.single_apply]

theorem actualPortSigmaBareLowerInverse432(s:Finset n)(J:Op n)(hSq:J*J= -cutM s)
    (hLeft:∀i j,i∉s→J i j=0)(j:n)(hj:j∈s):
    ∑i,(-J i j) • actualPortSigmaBareBasis432 s J i=Pi.single j 1:=by
  funext q
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hterm(i:n):(-J i j)*actualPortSigmaBareBasis432 s J i q= -(J q i*J i j):=by
    by_cases hi:i∈s
    · rw [actualPortSigmaBareLower432 s J i hi q]
      ring
    · rw [hLeft i j hi]
      simp
  calc
    _=∑i,-(J q i*J i j):=sum_congr rfl (fun i _=>hterm i)
    _= -((J*J) q j):=by rw [Matrix.mul_apply,Finset.sum_neg_distrib]
    _=_:=by
      rw [hSq,Matrix.neg_apply,neg_neg]
      by_cases h:q=j
      · subst q
        simp [cutM,Matrix.diagonal_apply,Pi.single_apply,hj]
      · simp [cutM,Matrix.diagonal_apply,Pi.single_apply,h]

theorem actualPortSigmaGrassLowerInverse432(s:Finset n)(J:Op n)(hSq:J*J= -cutM s)
    (hLeft:∀i j,i∉s→J i j=0)(j:n)(hj:j∈s):
    (∑i,(-J i j) • ExteriorAlgebra.ι ℂ (actualPortSigmaBareBasis432 s J i))=
      actualPortGrassGen432 j:=by
  simp only [←map_smul,←map_sum,actualPortSigmaBareLowerInverse432 s J hSq hLeft j hj,actualPortGrassGen432]

end
end Paper
#print axioms Paper.actualPortSigmaBareLower432
#print axioms Paper.actualPortSigmaBareUpper432
#print axioms Paper.actualPortSigmaBareLowerInverse432
#print axioms Paper.actualPortSigmaGrassLowerInverse432
