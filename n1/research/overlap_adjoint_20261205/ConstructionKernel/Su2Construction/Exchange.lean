import Su2Construction.ExchangeStatement
import Su2Construction.Quartic
import Su2Exchange.Proof

namespace XuGap.Su2Construction

theorem proveExchangeLaw : ExchangeLaw where
  coordinates := Exchange.proveTreeLaw
  integration := Exchange.proveGaugeIntegralLaw
  nonlinear := Exchange.proveNonlinearLaw
  replicas := Exchange.proveReplicaCriterion

theorem exchange_construction : ExchangeConstruction :=
  ⟨quartic_construction,proveExchangeLaw⟩

#print axioms exchange_construction

end XuGap.Su2Construction
