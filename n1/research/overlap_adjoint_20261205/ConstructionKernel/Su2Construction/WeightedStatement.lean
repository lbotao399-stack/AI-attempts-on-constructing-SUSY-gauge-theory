import Su2Construction.FineStatement
import Su2Weighted.Statement

namespace XuGap.Su2Construction

structure WeightedLaw : Prop where
  links : Weighted.LinkLaw
  weighted : Weighted.ConjugationLaw
  marks : Weighted.MarkLaw
  trace : Weighted.IdealLaw

def WeightedConstruction : Prop :=
  FineConstruction ∧ WeightedLaw

end XuGap.Su2Construction
