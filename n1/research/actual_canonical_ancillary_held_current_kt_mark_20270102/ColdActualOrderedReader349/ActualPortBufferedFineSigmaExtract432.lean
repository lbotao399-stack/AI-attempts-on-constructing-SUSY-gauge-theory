import ActualBufferedSubst432
import ActualPortPhysicalReflectedSigma432
import ActualPortNativeAntiGenerator432
/-! Canonical inverse of the actual original physical anti-reader
on the full Fine subspace. The source is extracted by literal flake
and crumb coordinates, not choice per mark or support. Same true
lower J Fourier rotation and both signs. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Reed Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

theorem actualPortBufferedNativeLowerReaderInverse432(s:Finset n)(J:Op n)(hSq:J*J= -cutM s)
    (hSupport:∀i r,r∉s→J i r=0)(q:n)(hq:q∈s):
    -(∑r,J q r•actualPortNativeFourierOp432 s J r)= -takeF q:=by
  have hterm:∀r,J q r•actualPortNativeFourierOp432 s J r=J q r• (-(∑t,J r t•takeF t)):=by
    intro r
    by_cases hr:r∈s
    · rw [actualPortNativeFourierOp432,if_pos hr]
    · rw [hSupport q r hr,zero_smul,zero_smul]
  simp_rw [hterm,smul_neg,Finset.sum_neg_distrib,neg_neg,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_smul,←Matrix.mul_apply,hSq,Matrix.neg_apply,cutM,Matrix.diagonal_apply,ite_smul,neg_smul,zero_smul,one_smul]
  simp [hq]

def actualPortBufferedDriftSigma432(s:Finset n)(J:Op n)(i:n):actualPortGrass432 n:=
  if i∈s then ∑r,J i r • actualPortGrassGen432 r else actualPortGrassGen432 i
def actualPortBufferedSigmaExtract432(s:Finset n)(J:Op n)(A:FC n):actualPortGrass432 n:=
  ∑t:Finset n,star (crumb (twist (star (flake s)) A) t) •
    ((t.sort (·≤·)).map (actualPortBufferedDriftSigma432 s J)).prod
theorem actualPortBufferedNativeAntiDrift432(s:Finset n)(J:Op n)
    (hSupport:∀i r,r∉s→J i r=0)(hJ:cc J=J)(hSq:J*J= -cutM s)(i:n):
    cc (actualPortNativeReaderAlg432 s J hSupport (actualPortBufferedDriftSigma432 s J i))=drift s i:=by
  unfold actualPortBufferedDriftSigma432 drift
  by_cases hi:i∈s
  · rw [if_pos hi,if_pos hi,map_sum,actualPortCCSum432]
    simp_rw [map_smul,cc_smul,actualPortNativeReaderAlgAntiGen432 s J hSupport hJ]
    have hr:∀r,star (J i r)=J i r:=fun r=>congr_fun (congr_fun hJ i) r
    simp_rw [hr]
    exact neg_injective (actualPortBufferedNativeLowerReaderInverse432 s J hSq hSupport i hi)
  · rw [if_neg hi,if_neg hi,actualPortNativeReaderAlgAntiGen432 s J hSupport hJ,
      actualPortNativeFourierOp432,if_neg hi]
theorem actualPortBufferedNativeAntiTag432(s:Finset n)(J:Op n)
    (hSupport:∀i r,r∉s→J i r=0)(hJ:cc J=J)(hSq:J*J= -cutM s)(w:List n):
    cc (actualPortNativeReaderAlg432 s J hSupport
      (w.map (actualPortBufferedDriftSigma432 s J)).prod)=
      (w.map (drift s)).prod:=by
  induction w with
  | nil=>simp [cc_one]
  | cons i w ih=>simp only [List.map_cons,List.prod_cons,map_mul,cc_mul,actualPortBufferedNativeAntiDrift432 s J hSupport hJ hSq,ih]
theorem actualPortBufferedNativeDriftTag432(s t:Finset n):
    ((t.sort (·≤·)).map (drift s)).prod=twist (flake s) (poke t):=by
  unfold poke Poly.tag cane
  change _=twist (flake s) (((t.sort (·≤·)).map put).prod)
  generalize t.sort (·≤·)=w
  induction w with
  | nil=>simp
  | cons i w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,←flake_put s i,ih]
theorem actualPortBufferedSigmaExtractRead432(s:Finset n)(J:Op n)
    (hSupport:∀i r,r∉s→J i r=0)(hJ:cc J=J)(hSq:J*J= -cutM s)(A:FC n)
    (hA:Plain (twist (star (flake s)) A)):
    cc (actualPortNativeReaderAlg432 s J hSupport (actualPortBufferedSigmaExtract432 s J A))=A:=by
  unfold actualPortBufferedSigmaExtract432
  rw [map_sum,actualPortCCSum432]
  simp_rw [map_smul,cc_smul,star_star,actualPortBufferedNativeAntiTag432 s J hSupport hJ hSq,
    actualPortBufferedNativeDriftTag432,←twist_scalar]
  rw [←map_sum,←hA.full]
  simpa only [star_star] using (twist_inv (star (flake s)) A)
theorem actualPortBufferedSigmaExtractUnsupported432(s t:Finset n)(A:FC n)
    (hA:Absorb t (twist (star (flake s)) A))(i:Finset n)(hi:¬i⊆t):
    star (crumb (twist (star (flake s)) A) i)=0:=by rw [hA.cold hi,star_zero]
end
end Paper
#print axioms Paper.actualPortBufferedNativeAntiDrift432
#print axioms Paper.actualPortBufferedNativeAntiTag432
#print axioms Paper.actualPortBufferedNativeDriftTag432
#print axioms Paper.actualPortBufferedSigmaExtractRead432
#print axioms Paper.actualPortBufferedSigmaExtractUnsupported432
