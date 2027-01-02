import Su2Construction.SchurStatement
import Su2Quartic.Statement

namespace XuGap.Su2Construction

structure QuarticLaw : Prop where
  measure : Quartic.ConditionalLaw
  coefficients : Quartic.ConnectedLaw
  marginal : Quartic.PhysicalLaw
  estimates : Quartic.RowLaw
  endpoints : Quartic.DifferenceLaw

def QuarticConstruction : Prop :=
  SchurConstruction ∧ QuarticLaw

end XuGap.Su2Construction
