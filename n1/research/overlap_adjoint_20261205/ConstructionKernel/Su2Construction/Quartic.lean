import Su2Construction.QuarticStatement
import Su2Construction.Schur
import Su2Quartic.Proof

namespace XuGap.Su2Construction

theorem proveQuarticLaw : QuarticLaw where
  measure := Quartic.proveConditionalLaw
  coefficients := Quartic.proveConnectedLaw
  marginal := Quartic.provePhysicalLaw
  estimates := Quartic.proveRowLaw
  endpoints := Quartic.proveDifferenceLaw

theorem quartic_construction : QuarticConstruction :=
  ⟨schur_construction,proveQuarticLaw⟩

#print axioms quartic_construction

end XuGap.Su2Construction
