import ActualPortMarkedPolynomialLocalOps432
import ActualPortHeatPairSubsetGaussian432
/-! Exact native anti-reader on entire finite Gaussian of an arbitrary
scalar times a quadratic form.  Every coefficient is conjugated
exactly once; literal ordered quadratic CAR products retained. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortCCFinsetSum432 {ι:Type*}(S:Finset ι)(f:ι→FC n):
    cc (∑i∈S,f i)=∑i∈S,cc (f i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [cc]
  | @insert i S hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi,cc_add,ih]
theorem actualPortCCPow432(V:FC n)(k:ℕ):cc (V^k)=(cc V)^k:=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ,cc_mul,ih,pow_succ]
def actualPortNativeReaderMassForm432(cut:Finset n)(J A:Op n):FC n:=
  (1/2:ℂ) • ∑i,∑j,star (A i j) •
    (actualPortNativeFourierOp432 cut J i*actualPortNativeFourierOp432 cut J j)
theorem actualPortNativeReaderGaussian432(cut:Finset n)(J A:Op n)
    (hSupport:∀i r,r∉cut→J i r=0)(hJ:cc J=J)(r:ℂ):
    cc (actualPortNativeReaderAlg432 cut J hSupport (actualPortGrassGaussian432 (r • A)))=
      ∑k∈Finset.range (Fintype.card n+1),
        (k.factorial:ℂ)⁻¹ • (star r • actualPortNativeReaderMassForm432 cut J A)^k:=by
  unfold actualPortGrassGaussian432
  rw [map_sum,actualPortCCFinsetSum432]
  apply Finset.sum_congr rfl
  intro k hk
  rw [actualPortHeatPairFormSmul432,map_smul,map_pow,map_smul,cc_smul,actualPortCCPow432,
    cc_smul,actualPortNativeReaderAlgAntiForm432 cut J A hSupport hJ]
  simp [actualPortNativeReaderMassForm432]
end
end Paper
#print axioms Paper.actualPortCCFinsetSum432
#print axioms Paper.actualPortCCPow432
#print axioms Paper.actualPortNativeReaderGaussian432
