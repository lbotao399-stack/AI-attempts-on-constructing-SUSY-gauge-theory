import ActualOldNativeSignedMixedDifference432

/-! Actual Columns §2 total-order discrete Taylor on genuine
arbitrary signed short lattice paths, including interleaved axes.
The finite signed path point is the original signedNet, and
negative differences use the exact stored predecessor. The
physical A0/T coefficient, exponential price and ordered alias
cutoff are retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped Matrix BigOperators

theorem actualOldSignedStepCoordAbs432(μ:Step)(j:Fin 4):
    |(actualOldSignedStepLift432 μ j:ℝ)|≤1:=by
  cases μ <;> simp [actualOldSignedStepLift432,actualOldPositiveStepLift432,Pi.single_apply] <;> split <;> norm_num

theorem actualOldSignedPathCoordAbs432(p:List Step)(r:LiftVector)(j:Fin 4):
    |(actualOldPathPoint432 actualOldSignedStepLift432 r p j:ℝ)|≤|(r j:ℝ)|+(p.length:ℝ):=by
  induction p with
  | nil=>simp [actualOldPathPoint432]
  | cons μ p ih=>
    rw [actualOldPathPointCons432,Pi.add_apply,Int.cast_add]
    exact (abs_add_le _ _).trans ((add_le_add ih (actualOldSignedStepCoordAbs432 μ j)).trans_eq (by simp;ring))

theorem actualOldSignedNegativeShiftAbs432(d:List Step)(j:Fin 4):
    |(actualOldSignedNegativeShift432 d j:ℝ)|≤(d.length:ℝ):=by
  induction d with
  | nil=>simp [actualOldSignedNegativeShift432]
  | cons μ d ih=>
    cases μ with
    | inl i=>
      simp only [actualOldSignedNegativeShift432,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    | inr i=>
      rw [actualOldSignedNegativeShift432,Pi.sub_apply,Int.cast_sub]
      have h:=actualOldSignedStepCoordAbs432 (.inl i) j
      change |(actualOldPositiveStepLift432 i j:ℝ)|≤1 at h
      exact (abs_sub _ _).trans ((add_le_add ih h).trans_eq (by simp))

theorem actualOldSignedPathPredecessorCentered432 (p:List Step)(P:ℕ)(r:LiftVector)(L:ℝ)
    (hr:∀j,|(r j:ℝ)|+(p.length:ℝ)+(P:ℝ)≤L/2):
    ∀q:List Step,List.Sublist q p→∀d:List Step,d.length=P→∀j,
      |((actualOldPathPoint432 actualOldSignedStepLift432 r q+actualOldSignedNegativeShift432 d) j:ℝ)|≤L/2:=by
  intro q hq d hd j
  rw [Pi.add_apply,Int.cast_add]
  have h0:=actualOldSignedPathCoordAbs432 q r j
  have h1:=actualOldSignedNegativeShiftAbs432 d j
  have h2:(q.length:ℝ)≤(p.length:ℝ):=by exact_mod_cast hq.length_le
  rw [hd] at h1
  have h:=hr j
  exact (abs_add_le _ _).trans ((add_le_add h0 h1).trans (by linarith))

theorem actualOldNativeA0PhysicalSignedPathTaylor432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:Fin 4)
    (hr:∀j,|(r j:ℝ)|+(p.length:ℝ)+(P:ℝ)≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    |K (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P K r|≤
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
  rw [←actualOldSignedPathPoint432]
  apply actualOldPathTaylorRemainder432 _ p P K r B hB
  intro q hq d hd
  rw [actualOldSignedMixedAbsolute432]
  let rr:=actualOldPathPoint432 actualOldSignedStepLift432 r q+actualOldSignedNegativeShift432 d
  let ds:=d.map actualOldSignedStepAxis432
  have hds:ds.length=P:=by simp [ds,hd]
  have hr':∀j,|(rr j:ℝ)|≤(step.L:ℝ)/2:=
    actualOldSignedPathPredecessorCentered432 p P r (step.L:ℝ) hr q hq d hd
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

theorem actualOldNativeTPhysicalSignedPathTaylor432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(p:List Step)(a b:HistTwo)
    (hr:∀j,|(r j:ℝ)|+(p.length:ℝ)+(P:ℝ)≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    |K (r+signedNet p)-actualOldPathTaylorPoly432 actualOldSignedStepLift432 p P K r|≤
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
  rw [←actualOldSignedPathPoint432]
  apply actualOldPathTaylorRemainder432 _ p P K r B hB
  intro q hq d hd
  rw [actualOldSignedMixedAbsolute432]
  let rr:=actualOldPathPoint432 actualOldSignedStepLift432 r q+actualOldSignedNegativeShift432 d
  let ds:=d.map actualOldSignedStepAxis432
  have hds:ds.length=P:=by simp [ds,hd]
  have hr':∀j,|(rr j:ℝ)|≤(step.L:ℝ)/2:=
    actualOldSignedPathPredecessorCentered432 p P r (step.L:ℝ) hr q hq d hd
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
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalSignedPathTaylor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTPhysicalSignedPathTaylor432
