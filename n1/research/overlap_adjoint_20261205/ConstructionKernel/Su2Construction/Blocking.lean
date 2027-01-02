import Su2Construction.BlockingStatement
import Su2Construction.Endpoint
import Su2Block.Proof

namespace XuGap.Su2Construction

theorem proveBlockingLaw : BlockingLaw where
  haar := Block.proveHaarBlock
  averaging := Block.proveAverageLaw
  kernel := Block.proveMajoranaBlock
  coefficients := Block.proveImageLaw

theorem blocking_construction : BlockingConstruction :=
  ⟨endpoint_construction,proveBlockingLaw⟩

#print axioms blocking_construction

end XuGap.Su2Construction
