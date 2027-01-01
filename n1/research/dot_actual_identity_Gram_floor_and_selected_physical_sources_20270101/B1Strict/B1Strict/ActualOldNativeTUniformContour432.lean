import ActualOldNativeTUniformOrderedDifference432
import ActualOldNativeFstarUniformComplexSeam432

/-! Same original corrected T physical Fourier price, uniform before
L and exact ordered fine differences. Uses literal real seam and actual
complex analytic source, no auxiliary physical scalar. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Step17Source.Occupied.Marked
open scoped Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

theorem actualOldNativeTUniformCellAnalytic432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(r:LiftVector):
    AnalyticAt ℂ (actualTComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [actualTComplexCellSymbol432,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply AnalyticAt.mul
  · unfold actualA0ComplexCellPhase432
    apply (actualHistoryExpAnalyticAt432 _).comp
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (((actualHistCoordAnalyticAt432 k _).comp
      (actualHistAliasAnalyticAt432 step.L l p)).mul analyticAt_const)
  · exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
      (actualOldNativeTUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU p hp l) i)) j

theorem actualOldNativeTUniformCellSeam432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)(r:LiftVector):
    ∀p axis,p∈actualHistoryComplexBox432 w→
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
      actualTComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualTComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r p:=by
  apply actualOldNativeMatrixComplexSeam432 _ w hw
    (fun p hp=>actualOldNativeTUniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs w hw hwU p hp r)
  intro p axis hp hq hr
  have hw0:w≤1/100:=hwU.trans (min_le_left _ _)
  have hOpen:∀q∈actualHistoryComplexBox432 w,q∈actualHistoryUniformOpenBox432:=by
    intro q hq
    rw [←actualHistoryUniformBoxEq432]
    exact actualOldNativeThinBoxMono432 w (1/100) hw0 q hq
  have hreal':∀i,(actualHistoryMomentumTranslate432 p (Pi.single axis 1) i).im=0:=by
    intro i;simp [actualHistoryMomentumTranslate432,Complex.mul_im,hr i]
  have hR:=actualHistoryUniformRealInside432 p (hOpen p hp) hr
  have hR':=actualHistoryUniformRealInside432 _ (hOpen _ hq) hreal'
  let f:=fun l:HistAlias step.L=>actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r •
    actualRegularTAlias (actualOldDiagonalHistory432 steps) step p l
  unfold actualTComplexCellSymbol432
  calc
    _=∑l:HistAlias step.L,f (actualHistoryAliasShift432 step.L step.hL axis l):=by
      apply Finset.sum_congr rfl
      intro l _
      dsimp [f]
      rw [actualOldNativeTRealAliasSeam432 steps step
        (fun s hs=>by have hh:3≤s.L:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega)
        (fun s hs=>hmin.trans_le (hκ s hs)) (by omega) (hmin.trans_le hκs) p axis hR hR' l,
        actualHistoryAliasMomentumSeam432 step.L (by omega) p axis l,
        actualA0ComplexCellPhasePeriod432]
    _=∑l:HistAlias step.L,f l:=(actualHistoryAliasShift432 step.L step.hL axis).sum_comp f

theorem actualOldNativeTDiffAnalytic432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h:∀r:LiftVector,AnalyticAt ℂ (actualTComplexCellSymbol432 S step r) p)
    (axes:List (Fin 4))(r:LiftVector)(i j:HistTwo):
    AnalyticAt ℂ (fun p=>actualOldTOrderedFineDiff432 axes (fun r=>actualTComplexCellSymbol432 S step r p) r i j) p:=by
  induction axes generalizing r with
  | nil=>exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h r) i)) j
  | cons μ axes ih=>
    change AnalyticAt ℂ ((fun p=>actualOldTOrderedFineDiff432 axes (fun r=>actualTComplexCellSymbol432 S step r p)
      (actualOldFineShift432 μ r) i j)-(fun p=>actualOldTOrderedFineDiff432 axes
      (fun r=>actualTComplexCellSymbol432 S step r p) r i j)) p
    exact (ih (actualOldFineShift432 μ r)).sub (ih r)

theorem actualOldNativeTPhysicalCellRestrict432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:Momentum):
    actualTComplexCellSymbol432 S step r (fun i=>(p i:ℂ))=
      actualOrdinaryCellSymbol step.L
        (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) r p:=by
  unfold actualTComplexCellSymbol432 actualOrdinaryCellSymbol
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  unfold actualA0ComplexCellPhase432 physicalCellPhase dotLift
  congr 2
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [histAliasMomentum,physicalAliasMomentum]
  push_cast
  have hc : (((step.L-1:ℕ):ℤ)/(2:ℤ))=(((step.L-1)/2:ℕ):ℤ) :=
    (Int.natCast_ediv (step.L-1) 2).symm
  have hC : ((((step.L-1:ℕ):ℤ)/(2:ℤ):ℤ):ℂ)=(((step.L-1)/2:ℕ):ℂ):=by
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) hc
  rw [hC]

theorem actualOldNativeTUniformPhysicalFineFourier432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (axes:List (Fin 4))(hAxes:axes.length+2≤step.J)
    (r z:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:HistTwo):
    |actualPhysicalFourierCoefficient (fun p=>actualOldTOrderedFineDiff432 axes
      (fun r=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias
        (actualOldDiagonalHistory432 steps) step (fun i=>(q i:ℂ)) l) r p) r) z i j|≤
      (Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
      ((2+Real.exp 1)*(6+2*Real.pi))^axes.length*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
       (step.L:ℝ)^(axes.length+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let S:=actualOldDiagonalHistory432 steps
  let f:=fun p:HistMomentum=>actualOldTOrderedFineDiff432 axes
    (fun r=>actualTComplexCellSymbol432 S step r p) r i j
  let C:=Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
    ((2+Real.exp 1)*(6+2*Real.pi))^axes.length*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
     (step.L:ℝ)^(axes.length+2)
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C; positivity
  have hA':DifferentiableOn ℂ f (actualHistoryComplexBox432 w):=by
    intro p hp
    exact (actualOldNativeTDiffAnalytic432 S step p
      (fun r=>actualOldNativeTUniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
        w hw hwU p hp r) axes r i j).differentiableAt.differentiableWithinAt
  have hSeam:ActualPhysicalScalarLocalSeam432 f w:=by
    intro p μ hp hq
    have h:∀r:LiftVector,actualTComplexCellSymbol432 S step r
      (actualHistoryMomentumTranslate432 p (Pi.single μ 1))=actualTComplexCellSymbol432 S step r p:=fun r=>
      actualOldNativeTUniformCellSeam432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
        w hw hwU r p μ hp hq
    unfold f
    rw [show (fun r=>actualTComplexCellSymbol432 S step r (actualHistoryMomentumTranslate432 p (Pi.single μ 1)))=
      (fun r=>actualTComplexCellSymbol432 S step r p) from funext h]
  have hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤C:=fun p hp=>
    actualOldNativeTUniformOrderedDifference432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w hw hwU p hp axes hAxes r hr i j
  have hh:=actualPhysicalScalarDecayFromBox432 f η w C hη hηw hC hA' hSeam hB z
  simp_rw [f,actualOldNativeTPhysicalCellRestrict432] at hh
  simpa [actualPhysicalFourierCoefficient,actualPhysicalScalarComplexCoeff432,C] using hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTUniformCellAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTUniformCellSeam432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTUniformPhysicalFineFourier432
