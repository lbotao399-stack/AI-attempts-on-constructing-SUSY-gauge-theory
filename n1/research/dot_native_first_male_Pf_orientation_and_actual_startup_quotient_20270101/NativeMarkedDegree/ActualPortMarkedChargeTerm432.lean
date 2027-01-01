import ActualPortMarkedSubsetDegree432
/-! Exact degree selection for the native doubled auxiliary Gaussian
after upper shift. The three top degrees count independently. For a
charge-selected word, only the filled lambda rank term survives; all
auxiliary insertions in upper sigma and all lower Gaussian internal
pair factors must disappear. No division by partition functions. -/
namespace Paper
open Finset
noncomputable section
set_option maxHeartbeats 500000

theorem actualPortMarkedChargeCount432(u v r a b m α β k d:ℕ)
    (hcharge:a+r=b+u)(hm:m≤a)(hd:d≤r)
    (hupper:2*α+m=u)(hlower:2*β+b+k=v)(hlambda:d+(a-m)+k=u+v):
    m=0 ∧ β=0 ∧ d=r ∧ 2*α=u ∧ b+k=v:=by omega

theorem actualPortMarkedChargeTerm432{n:Type*}[Fintype n][LinearOrder n]
    (S Q Λ:Finset n)(u v r a b m α β k d:ℕ)(z:actualPortGrass432 n)
    (hS:S.card=u)(hQ:Q.card=v)(hΛ:Λ.card=u+v)
    (hcharge:a+r=b+u)(hm:m≤a)(hd:d≤r)
    (hupper:actualPortSubsetDegree432 S (2*α+m) z)
    (hlower:actualPortSubsetDegree432 Q (2*β+b+k) z)
    (hlambda:actualPortSubsetDegree432 Λ (d+(a-m)+k) z)
    (hn:actualPortBerezinLight432 z≠0):m=0 ∧ β=0 ∧ d=r ∧ 2*α=u ∧ b+k=v:=by
  have hu:2*α+m=u:=by
    by_contra h
    exact hn (actualPortSubsetDegreeBerezinZero432 S _ z hupper (by simpa [hS] using h))
  have hv:2*β+b+k=v:=by
    by_contra h
    exact hn (actualPortSubsetDegreeBerezinZero432 Q _ z hlower (by simpa [hQ] using h))
  have hw:d+(a-m)+k=u+v:=by
    by_contra h
    exact hn (actualPortSubsetDegreeBerezinZero432 Λ _ z hlambda (by simpa [hΛ] using h))
  exact actualPortMarkedChargeCount432 u v r a b m α β k d hcharge hm hd hu hv hw
end
end Paper
#print axioms Paper.actualPortMarkedChargeCount432
#print axioms Paper.actualPortMarkedChargeTerm432
