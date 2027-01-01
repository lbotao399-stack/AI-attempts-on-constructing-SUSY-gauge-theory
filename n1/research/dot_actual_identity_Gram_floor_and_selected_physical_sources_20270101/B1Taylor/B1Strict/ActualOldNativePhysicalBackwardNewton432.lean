import ActualOldNativeBackwardTaylor432

/-! Actual A0 and corrected T scalar ordered differences on a
single lifted coordinate, and exact backward Newton remainder.
The negative predecessor is the base of the already certified
actual forward difference. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped Matrix BigOperators

theorem actualOldNativeA0PhysicalLiftDifference432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(μ:Fin 4)(a b:Fin 4)
    (hr:∀j,|(r j:ℝ)|≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    |actualOldNativeLiftRealOrdered432 μ P K r|≤((Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  intro S F K
  let f:=fun i:ℕ=>K (actualOldNativeLiftLine432 r μ i)
  have hz:actualOldNativeLiftLine432 r μ 0=r:=by simp [actualOldNativeLiftLine432,Pi.single_zero]
  have heq:=actualOldNativeLiftForwardRead432 K r μ P 0
  rw [hz] at heq
  rw [←heq]
  have hw:0<w:=hη.trans hηw
  have hI:∀n:ℕ,IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      F (actualOldNativeLiftLine432 r μ n) p a b) physicalMomentumBox:=by
    intro n
    have hC:DifferentiableOn ℂ (fun p=>actualA0ComplexCellSymbol432 S step (actualOldNativeLiftLine432 r μ n) p a b)
        (actualHistoryComplexBox432 w):=by
      intro p hp
      exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
        (actualOldNativeA0UniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
          w hw hwU p hp (actualOldNativeLiftLine432 r μ n)) a)) b).differentiableAt.differentiableWithinAt
    have hi:=actualOldNativeFourierIntegrable432 _ w hw hC z
    simpa only [F,actualOldNativeA0PhysicalCellRestrict432] using hi
  have he:actualOldNatOrderedDifference432 P f 0=
      actualPhysicalFourierCoefficient (fun p=>actualOldA0OrderedFineDiff432 (List.replicate P μ)
        (fun rr=>F rr p) (actualOldNativeLiftLine432 r μ 0)) z a b:=by
    change actualOldNatOrderedDifference432 P
      (fun n=>(actualPhysicalScalarComplexCoeff432 (fun p=>F (actualOldNativeLiftLine432 r μ n) p a b) z).re) 0=_
    rw [actualOldNativeRealFourierOrderedDifference432 _ z hI,
      actualOldNativeA0LineDifference432]
    rfl
  change |actualOldNatOrderedDifference432 P f 0|≤_
  rw [he,hz]
  have hh:=actualOldNativeA0UniformLiteralFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w η hη hηw hwU (List.replicate P μ) (by simpa using hP)
      r z hr a b
  simpa only [F,List.length_replicate] using hh

theorem actualOldNativeA0PhysicalBackwardNewton432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P n:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(μ:Fin 4)(a b:Fin 4)
    (hr:∀i≤n,∀j,|(actualOldNativeBackwardLiftLine432 r μ (i+P) j:ℝ)|≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let f:=fun i=>K (actualOldNativeBackwardLiftLine432 r μ i)
    |f n-actualOldNatNewtonPoly432 P f n|≤((Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(n:ℝ)^P:=by
  intro S F K f
  let B:ℝ:=((Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hB:0≤B:=by unfold B;positivity
  apply actualOldNativeBackwardNewton432 K r μ P n B hB
  intro i hi
  exact actualOldNativeA0PhysicalLiftDifference432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP (actualOldNativeBackwardLiftLine432 r μ (i+P)) z μ a b (hr i hi)

theorem actualOldNativeTPhysicalLiftDifference432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(μ:Fin 4)(a b:HistTwo)
    (hr:∀j,|(r j:ℝ)|≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    |actualOldNativeLiftRealOrdered432 μ P K r|≤((Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  intro S F K
  let f:=fun i:ℕ=>K (actualOldNativeLiftLine432 r μ i)
  have hz:actualOldNativeLiftLine432 r μ 0=r:=by simp [actualOldNativeLiftLine432,Pi.single_zero]
  have heq:=actualOldNativeLiftForwardRead432 K r μ P 0
  rw [hz] at heq
  rw [←heq]
  have hw:0<w:=hη.trans hηw
  have hI:∀n:ℕ,IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      F (actualOldNativeLiftLine432 r μ n) p a b) physicalMomentumBox:=by
    intro n
    have hC:DifferentiableOn ℂ (fun p=>actualTComplexCellSymbol432 S step (actualOldNativeLiftLine432 r μ n) p a b)
        (actualHistoryComplexBox432 w):=by
      intro p hp
      exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
        (actualOldNativeTUniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
          w hw hwU p hp (actualOldNativeLiftLine432 r μ n)) a)) b).differentiableAt.differentiableWithinAt
    have hi:=actualOldNativeFourierIntegrable432 _ w hw hC z
    simpa only [F,actualOldNativeTPhysicalCellRestrict432] using hi
  have he:actualOldNatOrderedDifference432 P f 0=
      actualPhysicalFourierCoefficient (fun p=>actualOldTOrderedFineDiff432 (List.replicate P μ)
        (fun rr=>F rr p) (actualOldNativeLiftLine432 r μ 0)) z a b:=by
    change actualOldNatOrderedDifference432 P
      (fun n=>(actualPhysicalScalarComplexCoeff432 (fun p=>F (actualOldNativeLiftLine432 r μ n) p a b) z).re) 0=_
    rw [actualOldNativeRealFourierOrderedDifference432 _ z hI,
      actualOldNativeTLineDifference432]
    rfl
  change |actualOldNatOrderedDifference432 P f 0|≤_
  rw [he,hz]
  have hh:=actualOldNativeTUniformPhysicalFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w η hη hηw hwU (List.replicate P μ) (by simpa using hP)
      r z hr a b
  simpa only [F,List.length_replicate] using hh

theorem actualOldNativeTPhysicalBackwardNewton432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P n:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(μ:Fin 4)(a b:HistTwo)
    (hr:∀i≤n,∀j,|(actualOldNativeBackwardLiftLine432 r μ (i+P) j:ℝ)|≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let K:=fun rr=>actualPhysicalFourierCoefficient (F rr) z a b
    let f:=fun i=>K (actualOldNativeBackwardLiftLine432 r μ i)
    |f n-actualOldNatNewtonPoly432 P f n|≤((Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(n:ℝ)^P:=by
  intro S F K f
  let B:ℝ:=((Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
  have hC0:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hB:0≤B:=by unfold B;positivity
  apply actualOldNativeBackwardNewton432 K r μ P n B hB
  intro i hi
  exact actualOldNativeTPhysicalLiftDifference432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
      w η hη hηw hwU P hP (actualOldNativeBackwardLiftLine432 r μ (i+P)) z μ a b (hr i hi)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalBackwardNewton432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTPhysicalBackwardNewton432
