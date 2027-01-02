import Su2Construction.WeightedStatement
import Su2Construction.Fine
import Su2Weighted.Proof

namespace XuGap.Su2Construction

theorem proveWeightedLaw : WeightedLaw where
  links := Weighted.proveLinkLaw
  weighted := Weighted.proveConjugationLaw
  marks := Weighted.proveMarkLaw
  trace := Weighted.proveIdealLaw

theorem weighted_construction : WeightedConstruction :=
  ⟨fine_construction,proveWeightedLaw⟩

#print axioms weighted_construction

end XuGap.Su2Construction
