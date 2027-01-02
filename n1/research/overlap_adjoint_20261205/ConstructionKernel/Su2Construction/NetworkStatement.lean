import Su2Construction.ScalarStatement
import Su2Network.Statement

namespace XuGap.Su2Construction

structure NetworkLaw : Prop where
  rotations : Network.RealChartLaw
  coefficients : Network.SeriesLaw
  rooted : Network.RootedLaw

def NetworkConstruction : Prop :=
  ScalarConstruction ∧ NetworkLaw

end XuGap.Su2Construction
