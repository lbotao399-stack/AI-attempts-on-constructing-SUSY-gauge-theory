import ActualPhysicalScalarCoverAbs432
import ActualOrdinaryA0FixedCellAnalyticSeam432

/-! Actual A0 full physical Fourier inversion and exact absolute
cover coefficients, for each literal physical cell r. Separate
flagship bare and compound donor terminals. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N:ℕ+}

def actualA0PhysicalScalar432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r:LiftVector)(i j:Fin 4)(p:Momentum):ℂ:=
  actualA0ComplexCellSymbol432 S step r (fun k=>(p k:ℂ)) i j

theorem actualA0PhysicalBoxReal432 (p:Momentum)(hp:p∈physicalMomentumBox):
    ActualHistoryRealCube432 (fun i=>(p i:ℂ)):=by
  intro i
  exact ⟨by simp,by simpa using (abs_le.mpr (hp i)).trans_lt (by linarith [Real.pi_pos])⟩

theorem actualA0PhysicalScalarCoeffAbs432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4):
    Summable (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432
      (actualA0PhysicalScalar432 S step r i j) z).re|):=by
  obtain ⟨w,hw,_,hA,hSeam⟩:=actualA0FixedCellAnalyticSeam432 S step r h
  let f:=fun p:HistMomentum=>actualA0ComplexCellSymbol432 S step r p i j
  have hf:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ f p:=by
    intro p hp
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hA p hp) i)) j
  have hs:ActualPhysicalScalarLocalSeam432 f w:=by
    intro p axis hp hq
    exact congrFun (congrFun (hSeam p axis hp hq) i) j
  exact actualPhysicalScalarCoverAbsFromAnalyticBox432 f w hw hf hs

theorem actualA0PhysicalScalarReconstruction432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4)(p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>((actualPhysicalScalarComplexCoeff432
      (actualA0PhysicalScalar432 S step r i j) z).re:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualA0PhysicalScalar432 S step r i j p.val):=by
  let f:=actualA0PhysicalScalar432 S step r i j
  have hc:ContinuousOn f physicalMomentumBox:=by
    intro x hx
    have hAnal:=h.analytic _ (actualA0PhysicalBoxReal432 x hx)
    have hCont:=((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hAnal i)) j).continuousAt
    have hEmb:Continuous (fun p:Momentum=>fun k=>(p k:ℂ)):=by
      apply continuous_pi; intro k
      exact Complex.continuous_ofReal.comp (continuous_apply k)
    exact (hCont.comp hEmb.continuousAt).continuousWithinAt
  have hs:ActualPhysicalSymbolCoordSeam432 f:=by
    intro x y hx hy k hSame hshift
    have he:actualHistoryMomentumTranslate432 (fun n=>(x n:ℂ)) (Pi.single k 1)=
        (fun n=>(y n:ℂ)):=by
      funext n
      by_cases hn:n=k
      · subst n
        simp [actualHistoryMomentumTranslate432,hshift]
      · simp [actualHistoryMomentumTranslate432,Pi.single_apply,hn,hSame n hn]
    have hy':ActualHistoryRealCube432
      (actualHistoryMomentumTranslate432 (fun n=>(x n:ℂ)) (Pi.single k 1)):=
      he.symm ▸ actualA0PhysicalBoxReal432 y hy
    have hEq:=h.seam _ k (actualA0PhysicalBoxReal432 x hx) hy'
    rw [he] at hEq
    exact congrFun (congrFun hEq i) j
  have hr:∀x∈physicalMomentumBox,f (-x)=star (f x):=by
    intro x hx
    have hEq:=h.reality _ (actualA0PhysicalBoxReal432 x hx)
    simpa [f,actualA0PhysicalScalar432,Pi.neg_apply] using congrFun (congrFun hEq i) j
  exact actualPhysicalSymbolFourierHasSum432 f hc hs hr
    (actualA0PhysicalScalarCoeffAbs432 S step r h i j) p

theorem actualFlagshipBareA0KernelCoeffEq432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N)(z:LiftVector)(i j:Fin 4):
    actualFlagshipBareA0Kernel432 steps step x z i j=
      (actualPhysicalScalarComplexCoeff432
        (actualA0PhysicalScalar432 (actualOrdinaryBareDiagonalHistory432 steps)
          step (actualOrdinaryStationaryOffset step.L x) i j) z).re:=by
  unfold actualFlagshipBareA0Kernel432 actualPhysicalScalarComplexCoeff432
    actualPhysicalFourierCoefficient actualFlagshipBareA0Cell432
  congr 2
  apply integral_congr_ae
  filter_upwards [] with p
  rw [actualA0PhysicalScalar432,actualA0PhysicalCellRestrict432]

theorem actualCompoundA0KernelCoeffEq432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N)(z:LiftVector)(i j:Fin 4):
    actualOrdinaryStationaryA0Kernel steps step x z i j=
      (actualPhysicalScalarComplexCoeff432
        (actualA0PhysicalScalar432 (actualDiagonalHistory steps)
          step (actualOrdinaryStationaryOffset step.L x) i j) z).re:=by
  unfold actualOrdinaryStationaryA0Kernel actualPhysicalScalarComplexCoeff432
    actualPhysicalFourierCoefficient actualOrdinaryStationaryA0Cell
  congr 2
  apply integral_congr_ae
  filter_upwards [] with p
  rw [actualA0PhysicalScalar432,actualA0PhysicalCellRestrict432]

theorem actualFlagshipBareA0CoverFourier432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (x:Paper.Lattice N)(i j:Fin 4)(p:ActualPhysicalClosedMomentum432):
    Summable (fun z:LiftVector=>|actualFlagshipBareA0Kernel432 steps step x z i j|) ∧
    HasSum (fun z:LiftVector=>(actualFlagshipBareA0Kernel432 steps step x z i j:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualFlagshipBareA0Cell432 steps step (actualOrdinaryStationaryOffset step.L x) p.val i j):=by
  let r:=actualOrdinaryStationaryOffset step.L x
  have h:=actualFlagshipBareA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r
  simp_rw [actualFlagshipBareA0KernelCoeffEq432]
  refine ⟨actualA0PhysicalScalarCoeffAbs432 _ step r h i j,?_⟩
  have hSum:=actualA0PhysicalScalarReconstruction432 _ step r h i j p
  simpa [actualA0PhysicalScalar432,actualFlagshipBareA0Cell432,
    actualA0PhysicalCellRestrict432,r] using hSum

theorem actualCompoundA0CoverFourier432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (x:Paper.Lattice N)(i j:Fin 4)(p:ActualPhysicalClosedMomentum432):
    Summable (fun z:LiftVector=>|actualOrdinaryStationaryA0Kernel steps step x z i j|) ∧
    HasSum (fun z:LiftVector=>(actualOrdinaryStationaryA0Kernel steps step x z i j:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualOrdinaryStationaryA0Cell steps step (actualOrdinaryStationaryOffset step.L x) p.val i j):=by
  let r:=actualOrdinaryStationaryOffset step.L x
  have h:=actualHardTwoA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r
  simp_rw [actualCompoundA0KernelCoeffEq432]
  refine ⟨actualA0PhysicalScalarCoeffAbs432 _ step r h i j,?_⟩
  have hSum:=actualA0PhysicalScalarReconstruction432 _ step r h i j p
  simpa [actualA0PhysicalScalar432,actualOrdinaryStationaryA0Cell,
    actualA0PhysicalCellRestrict432,r] using hSum

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0CoverFourier432
#print axioms Step17Source.Occupied.Marked.actualCompoundA0CoverFourier432
