import Su2Construction.EndpointStatement
import Su2Block.Statement

namespace XuGap.Su2Construction

structure BlockingLaw : Prop where
  haar : Block.HaarBlock
  averaging : Block.AverageLaw
  kernel : Block.MajoranaBlock
  coefficients : Block.ImageLaw

def BlockingConstruction : Prop :=
  EndpointConstruction ∧ BlockingLaw

end XuGap.Su2Construction
