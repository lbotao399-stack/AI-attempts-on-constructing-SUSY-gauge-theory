import ActualPortGrassFormNilpotence432
import ActualPortNativeReaderGaussian432
/-! The actual anti-reader finite Gaussian IS the analytic native
Fock exponential of its named quadratic generator. All high terms
vanish by exterior dimension through the actual CAR algebra map;
this is not a formal series identification. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortNativeReaderAnalyticGaussian432(cut:Finset n)(J A:Op n)
    (hSupport:∀i r,r∉cut→J i r=0)(hJ:cc J=J)(r:ℂ):
    cc (actualPortNativeReaderAlg432 cut J hSupport (actualPortGrassGaussian432 (r • A)))=
      exp (star r • actualPortNativeReaderMassForm432 cut J A):=by
  rw [actualPortNativeReaderGaussian432 cut J A hSupport hJ r,NormedSpace.exp_eq_tsum ℂ]
  symm
  apply tsum_eq_sum
  intro k hk
  have hn:Fintype.card n<2*k:=by simp only [Finset.mem_range,not_lt] at hk;omega
  have h:=actualPortNativeReaderAlgAntiForm432 cut J A hSupport hJ
  change cc (actualPortNativeReaderAlg432 cut J hSupport (actualPortGrassForm432 A))=
    actualPortNativeReaderMassForm432 cut J A at h
  have hz:(actualPortNativeReaderMassForm432 cut J A)^k=0:=by
    rw [←h,←actualPortCCPow432,←map_pow,actualPortGrassFormNilpotence432 A k hn,map_zero]
    simp
  rw [smul_pow,hz,smul_zero,smul_zero]
end
end Paper
#print axioms Paper.actualPortNativeReaderAnalyticGaussian432
