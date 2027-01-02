import Su2Construction.EndpointStatement
import Su2Construction.Thermodynamic
import Su2Mass.Proof

namespace XuGap.Su2Construction

theorem endpoint_construction : EndpointConstruction :=
  ⟨thermodynamic_construction,proveMassEndpoint⟩

#print axioms endpoint_construction

end XuGap.Su2Construction
