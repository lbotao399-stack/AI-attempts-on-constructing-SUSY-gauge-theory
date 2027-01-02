import ActualPortHeatPackedReaderLinear432
import ActualPortNativeReaderMassMarkOrder432
/-! Actual fixed-reference packed reader with centered PRE mass is
exactly the same reader of the marked source on the analytic mass-
propagated ket. Only the literal charge realness/support are used. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortHeatPackedAnalyticMassReader432(s:Finset n)(J C:Op n)
    (hSupport:∀i j,j∉s→(J*cutM s) i j=0)(hJ:cc J=J)(r:ℂ)
    (O:actualPortGrass432 n)(w:Wave n):
    actualPortHeatPackedReader432 s J hSupport (actualPortGrassGaussian432 (r • C)*O) w=
    actualPortHeatPackedReader432 s J hSupport O
      (acts (exp (star r • actualPortNativeReaderMassForm432 s (J*cutM s) C)) w):=by
  unfold actualPortHeatPackedReader432
  have hreal:cc (J*cutM s)=J*cutM s:=by rw [cc_mul,hJ,cut_real]
  rw [actualPortNativeReaderMassMarkOrder432 s (J*cutM s) C hSupport hreal r O w]
end
end Paper
#print axioms Paper.actualPortHeatPackedAnalyticMassReader432
