import ActualOldOrdinaryVariableSpinReal432
/-! True literal original variable B7 projection at real punctured
momentum, same actual v from physical aliases, f=D/Hden. Its
idempotent/Hermitian, occupied graph fix, empty kernel, and
Y=X† follow original graph normalization and actual real graph.
No complex analytic Hermiticity claimed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableBandRealParameters432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀s∈steps,s.L%2=1)(p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0):
    let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
    let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
    f*(1+actualOldOrdinaryPaperDot432 v)=1 ∧ star f=f ∧ ∀i,star (v i)=v i:=by
  dsimp
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
  let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
  have h:=actualOldOrdinaryVariableBandGraphParameters432 steps p hD hH
  have hv:∀i,star (v i)=v i:=fun i=>actualOldOrdinaryVariableGraphReal432 steps hodd p hp i
  have hd:star (1+actualOldOrdinaryPaperDot432 v)=1+actualOldOrdinaryPaperDot432 v:=by
    change conj (1+actualOldOrdinaryPaperDot432 v)=_
    unfold actualOldOrdinaryPaperDot432
    simp [hv,show ∀i,conj (v i)=v i from hv]
  have hD0:1+actualOldOrdinaryPaperDot432 v≠0:=by
    intro he
    have hf:=h.2
    change f*(1+actualOldOrdinaryPaperDot432 v)=1 at hf
    rw [he,mul_zero] at hf
    norm_num at hf
  have hf:f*(1+actualOldOrdinaryPaperDot432 v)=1:=h.2
  have hfr:star f=f:=by
    apply mul_right_cancel₀ hD0
    calc
      _=star (f*(1+actualOldOrdinaryPaperDot432 v)):=by rw [star_mul,hd];ring
      _=_:=by rw [hf,star_one]
  exact ⟨hf,hfr,hv⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableBandRealParameters432
