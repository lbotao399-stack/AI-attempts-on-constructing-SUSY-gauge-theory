import Su2Construction.BlockingStatement
import Su2Iteration.Statement

namespace XuGap.Su2Construction

structure IterationLaw : Prop where
  paths : Block.PathLaw
  dilation : Block.DilationLaw
  composition : Block.CompositionLaw
  marks : Block.RetainedLaw
  axial : Block.TransportLaw

def IterationConstruction : Prop :=
  BlockingConstruction ∧ IterationLaw

end XuGap.Su2Construction
