import Su2Construction.IterationStatement
import Su2Construction.Blocking
import Su2Iteration.Proof

namespace XuGap.Su2Construction

theorem proveIterationLaw : IterationLaw where
  paths := Block.provePathLaw
  dilation := Block.proveDilationLaw
  composition := Block.proveCompositionLaw
  marks := Block.proveRetainedLaw
  axial := Block.proveTransportLaw

theorem iteration_construction : IterationConstruction :=
  ⟨blocking_construction,proveIterationLaw⟩

#print axioms iteration_construction

end XuGap.Su2Construction
