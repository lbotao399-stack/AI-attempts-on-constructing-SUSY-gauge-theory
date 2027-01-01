import Su2Construction.ThermodynamicStatement
import Su2Mass.Statement

namespace XuGap.Su2Construction

def EndpointConstruction : Prop :=
  ThermodynamicConstruction ∧ MassEndpoint

end XuGap.Su2Construction
