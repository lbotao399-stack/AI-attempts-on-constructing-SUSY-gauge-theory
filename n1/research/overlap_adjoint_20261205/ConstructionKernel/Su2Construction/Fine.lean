import Su2Construction.FineStatement
import Su2Construction.Joint
import Su2Fine.Proof

namespace XuGap.Su2Construction

theorem proveFineLaw : FineLaw where
  wilson := Fine.proveWilsonLaw
  cells := Fine.proveCellLaw
  coefficient := Fine.proveLiftLaw
  inverse := Fine.proveFineInverseLaw

theorem fine_construction : FineConstruction :=
  ⟨joint_construction,proveFineLaw⟩

#print axioms fine_construction

end XuGap.Su2Construction
