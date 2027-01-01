import ActualOldNativeA0UniformOldHistory432
import ActualOldNativeA0OrderedFineDifferenceCap432
import ActualOldNativeFstarUniformComplexSeam432
import ActualOrdinaryA0RegularAliasAnalytic432

/-! Coimport-safe continuation of exact #2854 frozen original A0 bound. The appended actual mathematics is the exact previously independently checked uniform contour body. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
theorem actualOldNativeA0UniformConstantNonnegative432(J K:ℕ)(κmin w:ℝ)(hmin:0<κmin):
    0≤actualOldNativeA0UniformConstant432 J K κmin w:=by
  have hG:0≤actualOldHistUniformGhatUpper432 J κmin:=(actualOldHistUniformGhatUpperPositive432 J κmin hmin).le
  have hg:0<actualHistUniformPrincipalm432 K:=actualHistUniformPrincipalmPositive432 K
  have hD:0<actualOldHistUniformHRealLower432 K κmin:=actualOldHistUniformHRealLowerPositive432 K κmin hmin
  have hV:0<actualOldNativeA0VLower432 J K:=mul_pos (pow_pos (actualOldNativePrincipalBoxLowerPositive432 0) _)
    (actualHistUniformALowerPositive432 J)
  have hB:0<actualOldNativePrincipalBoxLower432 w:=actualOldNativePrincipalBoxLowerPositive432 w
  unfold actualOldNativeA0UniformConstant432 actualOldNativeOneStepFilterConstant432
    actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432
  positivity

theorem actualOldNativeA0UniformOrderedDifference432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)
    (axes:List (Fin 4))(hAxes:axes.length+2≤step.J)
    (r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:Fin 4):
    ‖actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432
      (actualOldDiagonalHistory432 steps) step r p) r i j‖≤
      Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      ((2+Real.exp 1)*(6+2*Real.pi))^axes.length*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
       (step.L:ℝ)^(axes.length+1):=by
  apply actualOldNativeA0OrderedFineDifferenceCap432
    (actualOldDiagonalHistory432 steps) step axes p r w
    (actualOldNativeA0UniformConstant432 J step.J κmin w) hw.le
    ((hwU.trans (min_le_left _ _)).trans (min_le_left _ _)) hp
    (actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin)
    hAxes hr
  intro l i j
  exact actualOldNativeA0UniformOldHistory432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
    w hw hwU p hp l i j
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0UniformOrderedDifference432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 Step17Source.Occupied.Marked XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option maxHeartbeats 2500000 in
theorem actualOldNativeA0UniformCellAnalytic432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(r:LiftVector):
    AnalyticAt ℂ (actualA0ComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r) p:=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  obtain ⟨hoW,hoWP,hoS⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  obtain ⟨hoP,hoPsmall,hoGlo⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  obtain ⟨hvW,hvsmall,hVlo⟩:=actualOldNativeA0VPhysicalNonzero432 J steps hA hJ κmin hmin hκ step hOdd hK1 hκs
  have hwT:w≤actualOldNativeTUniformWidth432 J K κmin:=hwU.trans (min_le_left _ _)
  have hwV:w≤actualOldNativeA0VWidth432 J K κmin:=hwU.trans (min_le_right _ _)
  have hw0:w≤1/100:=hwT.trans (min_le_left _ _)
  have hwo:w≤actualOldHistUniformHWidth432 K κmin:=(hwT.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hwp:w≤actualOldHistUniformPrincipalWidth432 K κmin:=by linarith
  have hOpen:∀q∈actualHistoryComplexBox432 w,q∈actualHistoryUniformOpenBox432:=by
    intro q hq
    rw [←actualHistoryUniformBoxEq432]
    exact actualOldNativeThinBoxMono432 w (1/100) hw0 q hq
  have hp':=actualHistoryUniformOpenInside432 p (hOpen p hp)
  have hLold:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hLout:∀s∈steps++[step],s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 K _ hAO s hs).1
  have hm:0<actualHistUniformPrincipalm432 K/2:=div_pos (actualHistUniformPrincipalmPositive432 K) (by norm_num)
  have hmp:∀q∈actualHistoryComplexBox432 w,
      O.b q≠0 ∧ (∀i,O.a q i≠0) ∧ (∀i,O.Ghat q i≠0):=by
    intro q hq
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    obtain ⟨hb,ha,hg⟩:=hoGlo q (actualOldNativeThinBoxMono432 w _ hwp q hq)
    exact ⟨norm_pos_iff.mp (hm.trans_le hb),fun i=>norm_pos_iff.mp (hm.trans_le (ha i)),
      fun i=>norm_pos_iff.mp (hm.trans_le (hg i))⟩
  have hNeg:-p∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  have hH:actualRegularHscalar O p≠0:=by
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact norm_pos_iff.mp ((div_pos (actualOldHistUniformHRealLowerPositive432 K κmin hmin) (by norm_num)).trans_le
      (hoS p (actualOldNativeThinBoxMono432 w _ hwo p hp)))
  have hV:histVregular S step p≠0:=by
    exact norm_pos_iff.mp ((div_pos (mul_pos (pow_pos (actualOldNativePrincipalBoxLowerPositive432 0) _)
      (actualHistUniformALowerPositive432 J)) (by norm_num)).trans_le
      (hVlo p (actualOldNativeThinBoxMono432 w _ hwV p hp)))
  have hLine:4*w≤actualHistPrincipalLineLowerConst432:=by
    unfold actualHistPrincipalLineLowerConst432
    apply (le_div_iff₀ (by positivity:0<3*Real.pi)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show Real.pi≤4 from Real.pi_lt_four.le) hw.le]
  have hBox:histLocalBoxPower step (histScale step.L p)≠0:=by
    unfold histLocalBoxPower
    exact pow_ne_zero _ (norm_pos_iff.mp ((actualOldNativePrincipalBoxLowerPositive432 w).trans_le
      (actualOldNativePrincipalBoxComplexLower432 step.L step.hL p w hw.le (by linarith) hLine
        (actualHistoryNumericalCubeWide432 p hp') (fun i=>(hp i).2.le))))
  apply actualA0ComplexCellSymbolAnalytic432
  intro l
  apply actualRegularA0AliasAnalyticAt432
  · exact actualOldHistoryUniformPoleAnalytic432 steps hLold _ (actualHistScaleNumericalCube432 step.L hOdd p hp')
  · intro l _
    exact actualOldHistoryUniformPoleAnalytic432 steps hLold _ (actualHistAliasNumericalCube432 step.L hOdd p hp' l)
  · intro l hl
    exact actualOldCumulativeNextNonprincipalSafe432 steps hLold step hOdd p hp' l (Finset.mem_erase.mp hl).1
  · rw [←actualOldNativeHistorySnoc432]
    exact actualOldHistoryUniformPoleAnalytic432 _ hLout _ (actualHistoryUniformOpenInside432 (-p) (hOpen _ hNeg))
  · exact mul_ne_zero (hmp p hp).1 (hmp (-p) hNeg).1
  · exact (hmp p hp).2.1
  · exact (hmp p hp).2.2
  · exact hH
  · exact hV
  · exact hBox

theorem actualOldNativeA0UniformCellSeam432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)(r:LiftVector):
    ∀p axis,p∈actualHistoryComplexBox432 w→
      actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
      actualA0ComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualA0ComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r p:=by
  apply actualOldNativeMatrixComplexSeam432 _ w hw
    (fun p hp=>actualOldNativeA0UniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs w hw hwU p hp r)
  intro p axis hp hq hr
  have hw0:w≤1/100:=(hwU.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hOpen:∀q∈actualHistoryComplexBox432 w,q∈actualHistoryUniformOpenBox432:=by
    intro q hq
    rw [←actualHistoryUniformBoxEq432]
    exact actualOldNativeThinBoxMono432 w (1/100) hw0 q hq
  have hreal':∀i,(actualHistoryMomentumTranslate432 p (Pi.single axis 1) i).im=0:=by
    intro i;simp [actualHistoryMomentumTranslate432,Complex.mul_im,hr i]
  have hSeam:=actualOldHistoryRealSeam432 steps (fun s hs=>by
    have h:3≤s.L:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega)
  exact actualA0ComplexCellRealSeam432 _ step (by omega) (hmin.trans_le hκs) hSeam.1
    (actualOldHistoryPrincipalSafe432 steps) (actualOldHistoryPositiveSplit432 steps (fun s hs=>hmin.trans_le (hκ s hs)))
    hSeam.2 r p axis (actualHistoryUniformRealInside432 p (hOpen p hp) hr)
    (actualHistoryUniformRealInside432 _ (hOpen _ hq) hreal')
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0UniformCellAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0UniformCellSeam432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 Step17Source.Occupied.Marked XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
theorem actualOldNativeA0DiffAnalytic432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (h:∀r:LiftVector,AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p)
    (axes:List (Fin 4))(r:LiftVector)(i j:Fin 4):
    AnalyticAt ℂ (fun p=>actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432 S step r p) r i j) p:=by
  induction axes generalizing r with
  | nil=>exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h r) i)) j
  | cons μ axes ih=>
    change AnalyticAt ℂ ((fun p=>actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432 S step r p)
      (actualOldFineShift432 μ r) i j)-(fun p=>actualOldA0OrderedFineDiff432 axes
      (fun r=>actualA0ComplexCellSymbol432 S step r p) r i j)) p
    exact (ih (actualOldFineShift432 μ r)).sub (ih r)

theorem actualOldNativeA0DiffSeam432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p q:HistMomentum)
    (h:∀r:LiftVector,actualA0ComplexCellSymbol432 S step r q=actualA0ComplexCellSymbol432 S step r p)
    (axes:List (Fin 4))(r:LiftVector)(i j:Fin 4):
    actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432 S step r q) r i j=
      actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432 S step r p) r i j:=by
  rw [show (fun r=>actualA0ComplexCellSymbol432 S step r q)=(fun r=>actualA0ComplexCellSymbol432 S step r p) from funext h]

theorem actualOldNativeA0UniformPhysicalFineFourier432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (axes:List (Fin 4))(hAxes:axes.length+2≤step.J)
    (r z:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:Fin 4):
    |(actualPhysicalScalarComplexCoeff432 (fun p=>actualOldA0OrderedFineDiff432 axes
      (fun r=>actualA0ComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r (fun i=>(p i:ℂ)))
      r i j) z).re|≤
      (Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      ((2+Real.exp 1)*(6+2*Real.pi))^axes.length*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
       (step.L:ℝ)^(axes.length+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let S:=actualOldDiagonalHistory432 steps
  let f:=fun p:HistMomentum=>actualOldA0OrderedFineDiff432 axes
    (fun r=>actualA0ComplexCellSymbol432 S step r p) r i j
  let C:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
    ((2+Real.exp 1)*(6+2*Real.pi))^axes.length*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
     (step.L:ℝ)^(axes.length+1)
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by unfold C; positivity
  have hA':DifferentiableOn ℂ f (actualHistoryComplexBox432 w):=by
    intro p hp
    exact (actualOldNativeA0DiffAnalytic432 S step p
      (fun r=>actualOldNativeA0UniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
        w hw hwU p hp r) axes r i j).differentiableAt.differentiableWithinAt
  have hSeam:ActualPhysicalScalarLocalSeam432 f w:=by
    intro p μ hp hq
    exact actualOldNativeA0DiffSeam432 S step p _ (fun r=>
      actualOldNativeA0UniformCellSeam432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
        w hw hwU r p μ hp hq) axes r i j
  have hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤C:=fun p hp=>
    actualOldNativeA0UniformOrderedDifference432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w hw hwU p hp axes hAxes r hr i j
  exact actualPhysicalScalarDecayFromBox432 f η w C hη hηw hC hA' hSeam hB z
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0UniformPhysicalFineFourier432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Step17Source.Occupied.Marked
open scoped BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
theorem actualOldNativeA0UniformWidthPositive432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ):
    0<actualOldNativeA0UniformWidth432 J step.J κmin:=by
  have hK1:1≤step.J:=by omega
  have hAO:=actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  have hi:0<actualOldHistUniformHWidth432 J κmin:=
    (actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ).1
  have ho:0<actualOldHistUniformHWidth432 step.J κmin:=
    (actualOldDiagonalHistoryUniformHscalarNonzero432 step.J _ hAO hK1 κmin hmin hκO).1
  have hv:0<actualOldNativeA0VWidth432 J step.J κmin:=
    (actualOldNativeA0VPhysicalNonzero432 J steps hA hJ κmin hmin hκ step hOdd hK1 hκs).1
  unfold actualOldNativeA0UniformWidth432 actualOldNativeTUniformWidth432
  exact lt_min (lt_min (by norm_num) (lt_min hi ho)) hv

theorem actualOldNativeA0PhysicalCellRestrict432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:Momentum):
    actualA0ComplexCellSymbol432 S step r (fun i=>(p i:ℂ))=
      actualOrdinaryCellSymbol step.L
        (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) r p:=by
  unfold actualA0ComplexCellSymbol432 actualOrdinaryCellSymbol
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

theorem actualOldNativeA0UniformLiteralFineFourier432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (axes:List (Fin 4))(hAxes:axes.length+2≤step.J)
    (r z:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:Fin 4):
    |actualPhysicalFourierCoefficient (fun p=>actualOldA0OrderedFineDiff432 axes
      (fun r=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias
        (actualOldDiagonalHistory432 steps) step (fun i=>(q i:ℂ)) l) r p) r) z i j|≤
      (Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      ((2+Real.exp 1)*(6+2*Real.pi))^axes.length*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
       (step.L:ℝ)^(axes.length+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  have hh:=actualOldNativeA0UniformPhysicalFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w η hη hηw hwU axes hAxes r z hr i j
  simp_rw [actualOldNativeA0PhysicalCellRestrict432] at hh
  simpa [actualPhysicalFourierCoefficient,actualPhysicalScalarComplexCoeff432] using hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0UniformWidthPositive432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0UniformLiteralFineFourier432
