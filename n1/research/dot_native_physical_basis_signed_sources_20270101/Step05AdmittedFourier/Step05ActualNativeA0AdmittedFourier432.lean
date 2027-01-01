import Step05ActualNativeA0AdmittedCoeffAbs432
import ActualOldPhysicalSymbolCoverFourierUnified432
import ActualOrdinaryA0FixedCellAnalyticSeam432
import ActualOrdinaryA0PhysicalCellRestriction432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def actualA0PhysicalScalar432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r:LiftVector)(i j:Fin 4)(p:Momentum):ℂ:=
  actualA0ComplexCellSymbol432 S step r (fun k=>(p k:ℂ)) i j

theorem actualA0PhysicalBoxReal432 (p:Momentum)(hp:p∈physicalMomentumBox):
    ActualHistoryRealCube432 (fun i=>(p i:ℂ)):=by
  intro i
  exact ⟨by simp,by simpa using (abs_le.mpr (hp i)).trans_lt (by linarith [Real.pi_pos])⟩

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

theorem rawTopNativeA0AdmittedFourierHasSum432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hLhist:∀s∈steps,1<s.L)(hOddhist:∀s∈steps,s.L%2=1)
    (r:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:Fin 4)(p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>
      (actualPhysicalFourierCoefficient
        (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualOldDiagonalHistory432 steps) step (fun k=>(q k:ℂ)) l) r) z i j:ℂ) *
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualOldDiagonalHistory432 steps) step (fun k=>(q k:ℂ)) l) r p.val i j):=by
  let S:=actualOldDiagonalHistory432 steps
  have h:ActualA0RealCellSource432 S step r:=actualFlagshipBareA0RealCellSource432 steps step hLhist hOddhist
    (fun s hs=>hmin.trans_le (hκ s hs)) (by omega) hOdd (by omega) (hmin.trans_le hκs) r
  have ha:=rawTopNativeA0AdmittedCoeffAbs432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs r hr i j
  have hab:Summable (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432 (actualA0PhysicalScalar432 S step r i j) z).re|):=by
    convert ha using 1
    funext z
    unfold actualPhysicalFourierCoefficient actualPhysicalScalarComplexCoeff432 actualA0PhysicalScalar432
    simp_rw [actualA0PhysicalCellRestrict432]
    rfl
  have hI:=actualPhysicalSymbolFourierHasSum432 (actualA0PhysicalScalar432 S step r i j)
    (actualA0PhysicalScalarContinuous432 S step r h i j)
    (actualA0PhysicalScalarCoordSeam432 S step r h i j)
    (actualA0PhysicalScalarReality432 S step r h i j) hab p
  convert hI using 1
  · funext z
    unfold actualPhysicalFourierCoefficient actualPhysicalScalarComplexCoeff432 actualA0PhysicalScalar432
    simp_rw [actualA0PhysicalCellRestrict432]
    rfl
  · exact (congrFun (congrFun (actualA0PhysicalCellRestrict432 S step r p.val) i) j).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedFourierHasSum432
