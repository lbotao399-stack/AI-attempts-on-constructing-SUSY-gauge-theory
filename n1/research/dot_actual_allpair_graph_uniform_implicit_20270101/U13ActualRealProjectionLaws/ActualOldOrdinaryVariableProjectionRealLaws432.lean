import ActualOldOrdinaryVariableBandRealParameters432
import ActualOldOrdinaryPaperBandProjectionLaws432
import ActualOldOrdinaryPaperProjectionGraphFixed432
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

theorem actualOldOrdinaryVariableProjectionRealLaws432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀s∈steps,s.L%2=1)(p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0):
    let P:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
    let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
    let X:=actualOldOrdinaryPaperGraphX432 v
    let Y:=actualOldOrdinaryPaperGraphY432 v
    P*P=P ∧ Pᴴ=P ∧ Xᴴ=Y ∧
    (∀a:Fin 2→ℂ,P *ᵥ actualOldOrdinarySpinJoin432 a (X *ᵥ a)=actualOldOrdinarySpinJoin432 a (X *ᵥ a)) ∧
    (∀b:Fin 2→ℂ,P *ᵥ actualOldOrdinarySpinJoin432 (-(Y *ᵥ b)) b=0):=by
  let P:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
  let v:=fun i=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 i) p
  let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
  have h:=actualOldOrdinaryVariableBandGraphParameters432 steps p hD hH
  obtain ⟨hf,hfr,hv⟩:=actualOldOrdinaryVariableBandRealParameters432 steps hodd p hp hD hH
  have hP:P=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i):=h.1
  change P*P=P ∧ Pᴴ=P ∧ (actualOldOrdinaryPaperGraphX432 v)ᴴ=actualOldOrdinaryPaperGraphY432 v ∧
    (∀a:Fin 2→ℂ,P *ᵥ actualOldOrdinarySpinJoin432 a (actualOldOrdinaryPaperGraphX432 v *ᵥ a)=
      actualOldOrdinarySpinJoin432 a (actualOldOrdinaryPaperGraphX432 v *ᵥ a)) ∧
    (∀b:Fin 2→ℂ,P *ᵥ actualOldOrdinarySpinJoin432 (-(actualOldOrdinaryPaperGraphY432 v *ᵥ b)) b=0)
  refine ⟨?_,?_,actualOldOrdinaryPaperGraphAdjoint432 v hv,?_,?_⟩
  · rw [hP];exact actualOldOrdinaryPaperBandProjectionIdempotent432 f v hf
  · rw [hP];exact actualOldOrdinaryPaperBandProjectionHermitian432 f v hf hfr hv
  · intro a;rw [hP];exact actualOldOrdinaryPaperGraphFixed432 f v hf a
  · intro b;rw [hP];exact actualOldOrdinaryPaperGraphEmpty432 f v hf b

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableProjectionRealLaws432
