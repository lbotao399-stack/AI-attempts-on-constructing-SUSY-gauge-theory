import Su2Construction.JointStatement
import Su2Fine.Statement

namespace XuGap.Su2Construction

structure FineLaw : Prop where
  wilson : Fine.WilsonLaw
  cells : Fine.CellLaw
  coefficient : Fine.LiftLaw
  inverse : Fine.FineInverseLaw

def FineConstruction : Prop :=
  JointConstruction ∧ FineLaw

end XuGap.Su2Construction
