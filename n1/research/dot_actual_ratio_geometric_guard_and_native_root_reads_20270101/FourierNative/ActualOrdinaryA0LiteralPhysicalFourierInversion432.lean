import ActualPhysicalSymbolCoverFourier432
import ActualOrdinaryA0PhysicalScalarAbsCore432

/-! Inversion for the actual original full real cell, using the exact
history-source seam and conjugate reality. No new coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
open Set

theorem actualA0PhysicalScalarContinuous432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4):ContinuousOn (actualA0PhysicalScalar432 S step r i j) physicalMomentumBox:=by
  intro p hp
  have hC : Continuous (fun q:Momentum=>fun k=>(q k:ℂ)) :=
    continuous_pi (fun k=>Complex.continuous_ofReal.comp (continuous_apply k))
  have hA:=h.analytic (fun k=>(p k:ℂ)) (actualA0PhysicalBoxReal432 p hp)
  exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA i) j).continuousAt.comp hC.continuousAt).continuousWithinAt

theorem actualA0PhysicalScalarCoordSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4):ActualPhysicalSymbolCoordSeam432 (actualA0PhysicalScalar432 S step r i j):=by
  intro p q hp hq a hSame hAxis
  have hT:actualHistoryMomentumTranslate432 (fun k=>(p k:ℂ)) (Pi.single a 1)=
      (fun k=>(q k:ℂ)):=by
    funext k
    by_cases hk:k=a
    · subst k
      simp [actualHistoryMomentumTranslate432,hAxis]
    · simp [actualHistoryMomentumTranslate432,Pi.single_eq_of_ne hk,hSame k hk]
  have hS:=h.seam (fun k=>(p k:ℂ)) a (actualA0PhysicalBoxReal432 p hp)
    (hT.symm ▸ actualA0PhysicalBoxReal432 q hq)
  rw [hT] at hS
  exact congrFun (congrFun hS i) j

theorem actualA0PhysicalScalarReality432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4):∀p∈physicalMomentumBox,
        actualA0PhysicalScalar432 S step r i j (-p)=star (actualA0PhysicalScalar432 S step r i j p):=by
  intro p hp
  have hS:=congrFun (congrFun (h.reality (fun k=>(p k:ℂ)) (actualA0PhysicalBoxReal432 p hp)) i) j
  unfold actualA0PhysicalScalar432
  have he:(fun k=>((-p) k:ℂ)) = -(fun k=>(p k:ℂ)):=by
    funext k; simp
  rw [he]
  simpa [Matrix.map_apply] using hS

theorem actualA0LiteralPhysicalFourierHasSum432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4)(p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>
      (actualPhysicalFourierCoefficient
        (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l) r) z i j:ℂ) *
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l) r p.val i j):=by
  have hI:=actualPhysicalSymbolFourierHasSum432 (actualA0PhysicalScalar432 S step r i j)
    (actualA0PhysicalScalarContinuous432 S step r h i j)
    (actualA0PhysicalScalarCoordSeam432 S step r h i j)
    (actualA0PhysicalScalarReality432 S step r h i j)
    (actualA0PhysicalScalarCoeffAbs432 S step r h i j) p
  convert hI using 1
  · funext z
    unfold actualPhysicalFourierCoefficient actualPhysicalScalarComplexCoeff432 actualA0PhysicalScalar432
    simp_rw [actualA0PhysicalCellRestrict432]
  · exact (congrFun (congrFun (actualA0PhysicalCellRestrict432 S step r p.val) i) j).symm

theorem actualFlagshipBareA0LiteralPhysicalFourierHasSum432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector)(i j:Fin 4)(p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>
      (actualPhysicalFourierCoefficient
        (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step (fun k=>(q k:ℂ)) l) r) z i j:ℂ) *
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step (fun k=>(q k:ℂ)) l) r p.val i j):=
  actualA0LiteralPhysicalFourierHasSum432 _ step r
    (actualFlagshipBareA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r) i j p

theorem actualHardTwoA0LiteralPhysicalFourierHasSum432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector)(i j:Fin 4)(p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>
      (actualPhysicalFourierCoefficient
        (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualDiagonalHistory steps) step (fun k=>(q k:ℂ)) l) r) z i j:ℂ) *
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualDiagonalHistory steps) step (fun k=>(q k:ℂ)) l) r p.val i j):=
  actualA0LiteralPhysicalFourierHasSum432 _ step r
    (actualHardTwoA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r) i j p

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0LiteralPhysicalFourierHasSum432

#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0LiteralPhysicalFourierHasSum432
#print axioms Step17Source.Occupied.Marked.actualHardTwoA0LiteralPhysicalFourierHasSum432
