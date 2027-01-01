import ActualOldNativePathHomogeneousPrice432

/-! Each fixed total order of the actual physical signed path
polynomial, priced by its genuine occurrence multiplicity.
The coefficient only needs the rooted derivative guard,
not that the distant whole path remains in the fine cell. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped Matrix BigOperators

theorem actualOldNativeA0PhysicalSignedPathHomogeneous432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:Fin 4)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    |actualOldPathHomogeneous432 actualOldSignedStepLift432 p P K r|≤
      ((Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(p.length:ℝ)^P:=by
  intro S F K
  let B:ℝ:=((Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hB:0≤B:=by unfold B;positivity
  have hI:∀rr:LiftVector,IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      F rr p a b) physicalMomentumBox:=by
    intro rr
    have hC:DifferentiableOn ℂ (fun p=>actualA0ComplexCellSymbol432 S step rr p a b)
        (actualHistoryComplexBox432 w):=by
      intro p hp
      exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
        (actualOldNativeA0UniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
          w hw hwU p hp rr) a)) b).differentiableAt.differentiableWithinAt
    have hi:=actualOldNativeFourierIntegrable432 _ w hw hC z
    simpa only [F,actualOldNativeA0PhysicalCellRestrict432] using hi
  rw [mul_comm]
  apply actualOldPathHomogeneousPrice432 _ p P K r B hB
  intro d hd
  rw [actualOldSignedMixedAbsolute432]
  let rr:=r+actualOldSignedNegativeShift432 d
  let ds:=d.map actualOldSignedStepAxis432
  have hds:ds.length=P:=by simp [ds,hd]
  have hr':∀j,|(rr j:ℝ)|≤(step.L:ℝ)/2:=by
    intro j
    dsimp [rr]
    rw [Int.cast_add]
    have hh:=actualOldSignedNegativeShiftAbs432 d j
    rw [hd] at hh
    exact (abs_add_le _ _).trans ((add_le_add le_rfl hh).trans (hr j))
  have he:actualOldPathOrderedDiff432 actualOldPositiveStepLift432 ds K rr=
      actualPhysicalFourierCoefficient (fun p=>actualOldA0OrderedFineDiff432 ds
        (fun rr=>F rr p) rr) z a b:=by
    have hh:=(actualOldPathComplexFourierOrdered432 actualOldPositiveStepLift432 ds
      (fun rr p=>F rr p a b) z hI).2 rr
    rw [actualOldPathA0MatrixDifference432] at hh
    exact hh
  change |actualOldPathOrderedDiff432 actualOldPositiveStepLift432 ds K rr|≤B
  rw [he]
  have hh:=actualOldNativeA0UniformLiteralFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w η hη hηw hwU ds (by rwa [hds]) rr z hr' a b
  simpa only [B,F,hds] using hh

theorem actualOldNativeTPhysicalSignedPathHomogeneous432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:HistTwo)
    (hr:∀j,|(r j:ℝ)|+(P:ℝ)≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    |actualOldPathHomogeneous432 actualOldSignedStepLift432 p P K r|≤
      ((Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(p.length:ℝ)^P:=by
  intro S F K
  let B:ℝ:=((Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hB:0≤B:=by unfold B;positivity
  have hI:∀rr:LiftVector,IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      F rr p a b) physicalMomentumBox:=by
    intro rr
    have hC:DifferentiableOn ℂ (fun p=>actualTComplexCellSymbol432 S step rr p a b)
        (actualHistoryComplexBox432 w):=by
      intro p hp
      exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
        (actualOldNativeTUniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
          w hw hwU p hp rr) a)) b).differentiableAt.differentiableWithinAt
    have hi:=actualOldNativeFourierIntegrable432 _ w hw hC z
    simpa only [F,actualOldNativeTPhysicalCellRestrict432] using hi
  rw [mul_comm]
  apply actualOldPathHomogeneousPrice432 _ p P K r B hB
  intro d hd
  rw [actualOldSignedMixedAbsolute432]
  let rr:=r+actualOldSignedNegativeShift432 d
  let ds:=d.map actualOldSignedStepAxis432
  have hds:ds.length=P:=by simp [ds,hd]
  have hr':∀j,|(rr j:ℝ)|≤(step.L:ℝ)/2:=by
    intro j
    dsimp [rr]
    rw [Int.cast_add]
    have hh:=actualOldSignedNegativeShiftAbs432 d j
    rw [hd] at hh
    exact (abs_add_le _ _).trans ((add_le_add le_rfl hh).trans (hr j))
  have he:actualOldPathOrderedDiff432 actualOldPositiveStepLift432 ds K rr=
      actualPhysicalFourierCoefficient (fun p=>actualOldTOrderedFineDiff432 ds
        (fun rr=>F rr p) rr) z a b:=by
    have hh:=(actualOldPathComplexFourierOrdered432 actualOldPositiveStepLift432 ds
      (fun rr p=>F rr p a b) z hI).2 rr
    rw [actualOldPathTMatrixDifference432] at hh
    exact hh
  change |actualOldPathOrderedDiff432 actualOldPositiveStepLift432 ds K rr|≤B
  rw [he]
  have hh:=actualOldNativeTUniformPhysicalFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w η hη hηw hwU ds (by rwa [hds]) rr z hr' a b
  simpa only [B,F,hds] using hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalSignedPathHomogeneous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTPhysicalSignedPathHomogeneous432
