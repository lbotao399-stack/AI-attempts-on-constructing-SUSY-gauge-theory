import Su2Construction.ScalarStatement
import Su2Construction.Weighted
import Su2Scalar.Proof

namespace XuGap.Su2Construction

theorem proveScalarLaw : ScalarLaw where
  orientation := Scalar.provePositiveLaw
  normalization := Scalar.proveFlatLaw
  logarithm := Scalar.proveExpansionLaw

theorem scalar_construction : ScalarConstruction :=
  ⟨weighted_construction,proveScalarLaw⟩

#print axioms scalar_construction

end XuGap.Su2Construction
