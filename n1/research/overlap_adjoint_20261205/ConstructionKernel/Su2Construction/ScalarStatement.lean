import Su2Construction.WeightedStatement
import Su2Scalar.Statement

namespace XuGap.Su2Construction

structure ScalarLaw : Prop where
  orientation : Scalar.PositiveLaw
  normalization : Scalar.FlatLaw
  logarithm : Scalar.ExpansionLaw

def ScalarConstruction : Prop :=
  WeightedConstruction ∧ ScalarLaw

end XuGap.Su2Construction
