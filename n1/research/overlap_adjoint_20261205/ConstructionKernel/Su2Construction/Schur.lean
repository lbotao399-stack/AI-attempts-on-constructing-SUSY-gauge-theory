import Su2Construction.SchurStatement
import Su2Construction.Network
import Su2Schur.Proof

namespace XuGap.Su2Construction

theorem proveSchurLaw : SchurLaw where
  integral := Schur.proveGrassmannLaw
  zeroModes := Schur.proveModeLaw
  sources := Schur.proveCoefficientLaw
  locality := Schur.proveKernelLaw
  radius := Schur.proveOutputChartLaw

theorem schur_construction : SchurConstruction :=
  ⟨network_construction,proveSchurLaw⟩

#print axioms schur_construction

end XuGap.Su2Construction
