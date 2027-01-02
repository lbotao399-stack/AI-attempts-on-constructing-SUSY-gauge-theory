import Su2Construction.NetworkStatement
import Su2Schur.Statement

namespace XuGap.Su2Construction

structure SchurLaw : Prop where
  integral : Schur.GrassmannLaw
  zeroModes : Schur.ModeLaw
  sources : Schur.CoefficientLaw
  locality : Schur.KernelLaw
  radius : Schur.OutputChartLaw

def SchurConstruction : Prop :=
  NetworkConstruction ∧ SchurLaw

end XuGap.Su2Construction
