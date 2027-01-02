import Su2Construction.QuarticStatement
import Su2Exchange.Statement

namespace XuGap.Su2Construction

structure ExchangeLaw : Prop where
  coordinates : Exchange.TreeLaw
  integration : Exchange.GaugeIntegralLaw
  nonlinear : Exchange.NonlinearLaw
  replicas : Exchange.ReplicaCriterion

def ExchangeConstruction : Prop :=
  QuarticConstruction ∧ ExchangeLaw

end XuGap.Su2Construction
