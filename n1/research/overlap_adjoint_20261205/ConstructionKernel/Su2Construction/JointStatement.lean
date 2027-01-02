import Su2Construction.IterationStatement
import Su2Joint.Statement

namespace XuGap.Su2Construction

structure JointLaw : Prop where
  norm : Joint.ExteriorLaw
  conditional : Joint.GaussianLaw
  density : Joint.DensityLaw
  sources : Joint.SourceLaw
  scales : Joint.RescalingLaw

def JointConstruction : Prop :=
  IterationConstruction ∧ JointLaw

end XuGap.Su2Construction
