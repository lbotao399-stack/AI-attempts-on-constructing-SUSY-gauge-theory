import Su2Construction.JointStatement
import Su2Construction.Iteration
import Su2Joint.Proof

namespace XuGap.Su2Construction

theorem proveJointLaw : JointLaw where
  norm := Joint.proveExteriorLaw
  conditional := Joint.proveGaussianLaw
  density := Joint.proveDensityLaw
  sources := Joint.proveSourceLaw
  scales := Joint.proveRescalingLaw

theorem joint_construction : JointConstruction :=
  ⟨iteration_construction,proveJointLaw⟩

#print axioms joint_construction

end XuGap.Su2Construction
