import ActualHistoryMomentumPartialAnalytic432
import ActualHistoryPoleAnalytic432
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact actual line receipts of the literal exterior recursion
from analytic physical coefficient functions. No abstract numerical
bound: each tested function is the true u, lower v0, coordinate
multiplier or finite actual contraction. The remaining analytic
preservation of histAnalyticDiv across zero is a separate donor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set
open scoped Topology BigOperators

def ActualHistExteriorAnalytic432 (D:Set HistMomentum)(u:HistExteriorSymbol):Prop:=
  ∀J:Finset (Fin 4),AnalyticOnNhd ℂ (fun p=>u p J) D

theorem actualHistoryExteriorCoordinateAnalytic432 (ε:ℤ)(a:Fin 4)(D:Set HistMomentum):
    AnalyticOnNhd ℂ (histExteriorCoordinate432 ε a) D:=by
  intro p hp
  unfold histExteriorCoordinate432
  exact ((analyticAt_const.mul (actualHistCoordAnalyticAt432 a p)).cexp').sub analyticAt_const

theorem actualHistoryExteriorCoeffAnalytic432 (ε:ℤ)(d:ℕ)(D:Set HistMomentum)
    (K:Finset (Fin 4))(b:Fin 4):
    AnalyticOnNhd ℂ (fun p=>actualHistExteriorContractCoeff432 ε d p K b) D:=by
  intro p hp
  by_cases h:b.val<d ∧ b∉K
  · simp only [actualHistExteriorContractCoeff432,h,if_true]
    exact analyticAt_const.mul (actualHistoryExteriorCoordinateAnalytic432 ε b D p hp)
  · simp [actualHistExteriorContractCoeff432,h]
    exact analyticAt_const

theorem actualHistoryExteriorContractAnalytic432 (ε:ℤ)(d:ℕ)(D:Set HistMomentum)
    (u:HistExteriorSymbol)(h:ActualHistExteriorAnalytic432 D u):
    ActualHistExteriorAnalytic432 D (histExteriorContract ε d u):=by
  intro J p hp
  have he:(fun q=>histExteriorContract ε d u q J)=fun q=>
      ∑b:Fin 4,actualHistExteriorContractCoeff432 ε d q J b*u q (insert b J):=by
    funext q
    exact actualHistExteriorContractCoeffRead432 ε d u q J
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun b _=>
    (actualHistoryExteriorCoeffAnalytic432 ε d D J b p hp).mul (h (insert b J) p hp)

/-- Direct lower-step line receipts from actual analytic u and its
literal lower evaluation lift v0 (not any replacement preimage). -/
theorem actualHistoryLiftOneStepReceipts432 (ε:ℤ)(d:ℕ)(hd:d<4)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (u:HistExteriorSymbol)(hu:ActualHistExteriorAnalytic432 D u)
    (hv0:ActualHistExteriorAnalytic432 D (actualHistExteriorEvalLower432 ε d hd u)):
    ActualHistLiftNoMaxLine432 ε d hd D u ∧ ActualHistLiftMaxLine432 ε d hd D u:=by
  let a:Fin 4:=⟨d,hd⟩
  let v0:=actualHistExteriorEvalLower432 ε d hd u
  let F:HistExteriorSymbol:=fun q J=>u q J-histExteriorContract ε d v0 q J
  have hcv:=actualHistoryExteriorContractAnalytic432 ε d D v0 hv0
  have hF:ActualHistExteriorAnalytic432 D F:=by
    intro J p hp
    exact (hu J p hp).sub (hcv J p hp)
  constructor
  · intro p hp J _
    exact ⟨actualHistoryMomentumLineDifferentiable432 D hDom _ (hF J) p hp a,
      actualHistoryMomentumPartialLineContinuous432 D hDom _ (hF J) p hp a⟩
  · intro p hp K _
    have hQ:AnalyticOnNhd ℂ (histExteriorCoordinateMul432 ε a (fun q=>u q (insert a K))) D:=by
      intro q hq
      exact (actualHistoryExteriorCoordinateAnalytic432 ε a D q hq).mul (hu (insert a K) q hq)
    have hTerm (b:Fin 4):AnalyticOnNhd ℂ
        (fun q=>actualHistExteriorContractCoeff432 ε d q K b*F q (insert b K)) D:=by
      intro q hq
      exact (actualHistoryExteriorCoeffAnalytic432 ε d D K b q hq).mul (hF (insert b K) q hq)
    refine ⟨actualHistoryMomentumLineDifferentiable432 D hDom _ (hu (insert a K)) p hp a,
      actualHistoryMomentumPartialLineContinuous432 D hDom _ hQ p hp a,?_,?_⟩
    · intro b t ht
      have h:=actualHistoryMomentumLineDifferentiable432 D hDom _ (hTerm b) p hp a t ht
      have he:Function.update (histMomentumLine p a t) a = Function.update p a:=by
        funext z
        funext j
        by_cases h:j=a <;> simp [histMomentumLine,h]
      change DifferentiableAt ℂ (fun z:ℂ=>actualHistExteriorContractCoeff432 ε d (Function.update (histMomentumLine p a t) a z) K b * F (Function.update (histMomentumLine p a t) a z) (insert b K)) (histMomentumLine p a t a)
      rw [he]
      have hpoint:histMomentumLine p a t a=(t:ℂ)*p a:=by simp [histMomentumLine]
      rw [hpoint]
      exact h
    · intro b
      exact (actualHistoryMomentumPartialLineContinuous432 D hDom _ (hTerm b) p hp a).intervalIntegrable

/-- Precise recursive analytic bank: only literal lower lift outputs
need analytic preservation. This avoids asserting an unavailable
global analytic identity for arbitrary principal symbols. -/
def ActualHistLiftRecursiveAnalytic432 (ε:ℤ)(D:Set HistMomentum):ℕ→HistExteriorSymbol→Prop
  | 0,_=>True
  | d+1,u=>if hd:d<4 then ActualHistExteriorAnalytic432 D u ∧
      ActualHistExteriorAnalytic432 D (actualHistExteriorEvalLower432 ε d hd u) ∧
      ActualHistLiftRecursiveAnalytic432 ε D d (fun p J=>u (Function.update p (⟨d,hd⟩:Fin 4) 0) J)
    else True

theorem actualHistLiftLineReceiptsFromAnalytic432 (ε:ℤ)(D:Set HistMomentum)
    (hDom:ActualHistLiftLocalDomain432 D)(d:ℕ)(u:HistExteriorSymbol)
    (h:ActualHistLiftRecursiveAnalytic432 ε D d u):ActualHistLiftLineReceipts432 ε D d u:=by
  induction d generalizing u with
  | zero=>trivial
  | succ d ih=>
    by_cases hd:d<4
    · rw [ActualHistLiftRecursiveAnalytic432,dif_pos hd] at h
      rw [ActualHistLiftLineReceipts432,dif_pos hd]
      have hs:=actualHistoryLiftOneStepReceipts432 ε d hd D hDom u h.1 h.2.1
      exact ⟨hs.1,hs.2,ih _ h.2.2⟩
    · rw [ActualHistLiftLineReceipts432,dif_neg hd]
      trivial

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistLiftLineReceiptsFromAnalytic432
