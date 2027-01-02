import ActualPortNativeReaderAnalyticGaussian432
import ActualPortGrassmannEvenGaussian432
/-! Exact order of the genuine mass exponential and arbitrary native
PRE mark. Even Gaussian commutes in actual exterior algebra; the
reader is an algebra hom followed by cc, so the mass acts on the
same ket before the mark without a Grassmann sign. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 600000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortNativeReaderMassMarkOrder432(cut:Finset n)(J A:Op n)
    (hSupport:∀i r,r∉cut→J i r=0)(hJ:cc J=J)(r:ℂ)
    (O:actualPortGrass432 n)(w:Wave n):
    acts (cc (actualPortNativeReaderAlg432 cut J hSupport
      (actualPortGrassGaussian432 (r • A)*O))) w=
    acts (cc (actualPortNativeReaderAlg432 cut J hSupport O))
      (acts (exp (star r • actualPortNativeReaderMassForm432 cut J A)) w):=by
  rw [(actualPortGrassGaussianCommute432 (r • A) O).eq,map_mul,cc_mul,
    actualPortNativeReaderAnalyticGaussian432 cut J A hSupport hJ r,act_mul]
end
end Paper
#print axioms Paper.actualPortNativeReaderMassMarkOrder432
