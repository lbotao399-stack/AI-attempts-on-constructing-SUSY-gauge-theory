import ActualOldNativePhysicalLineDifference432

/-! Original Columns §2 finite-difference Taylor along a single
actual positive coordinate segment. Exact physical A0/T source
Fourier integral and same ordered fine differences. The centered
short segment is retained explicitly; no cross-cell seam or
multivariate/larger physical fitted root asserted here. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped Matrix BigOperators

theorem actualOldNativeA0PhysicalLineNewton432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (P n:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(μ:Fin 4)(a b:Fin 4)
    (hr:∀i≤n,∀j,|(actualOldNativeLiftLine432 r μ i j:ℝ)|≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) rr
    let f:=fun i:ℕ=>actualPhysicalFourierCoefficient (F (actualOldNativeLiftLine432 r μ i)) z a b
    |f n-actualOldNatNewtonPoly432 P f n|≤
      ((Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(n:ℝ)^P:=by
  intro S F f
  let B:ℝ:=(Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
      (step.L:ℝ)^(P+1))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hB:0≤B:=by unfold B; positivity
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
  have hD:∀i≤n,|actualOldNatOrderedDifference432 P f i|≤B:=by
    intro i hi
    have he:actualOldNatOrderedDifference432 P f i=
        actualPhysicalFourierCoefficient (fun p=>actualOldA0OrderedFineDiff432 (List.replicate P μ)
          (fun rr=>F rr p) (actualOldNativeLiftLine432 r μ i)) z a b:=by
      change actualOldNatOrderedDifference432 P
        (fun n=>(actualPhysicalScalarComplexCoeff432 (fun p=>F (actualOldNativeLiftLine432 r μ n) p a b) z).re) i=_
      rw [actualOldNativeRealFourierOrderedDifference432 _ z hI,
        actualOldNativeA0LineDifference432]
      rfl
    rw [he]
    have hh:=actualOldNativeA0UniformLiteralFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs w η hη hηw hwU (List.replicate P μ) (by simpa using hP)
        (actualOldNativeLiftLine432 r μ i) z (hr i hi) a b
    simpa only [B,F,List.length_replicate] using hh
  exact actualOldNatNewtonRemainder432 P f n B hB hD

theorem actualOldNativeTPhysicalLineNewton432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w η:ℝ)(hη:0<η)(hηw:η<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (P n:ℕ)(hP:P+2≤step.J)(r z:LiftVector)(μ:Fin 4)(a b:HistTwo)
    (hr:∀i≤n,∀j,|(actualOldNativeLiftLine432 r μ i j:ℝ)|≤(step.L:ℝ)/2):
    let S:=actualOldDiagonalHistory432 steps
    let F:=fun rr=>actualOrdinaryCellSymbol step.L (fun l q=>actualRegularTAlias S step (fun i=>(q i:ℂ)) l) rr
    let f:=fun i:ℕ=>actualPhysicalFourierCoefficient (F (actualOldNativeLiftLine432 r μ i)) z a b
    |f n-actualOldNatNewtonPoly432 P f n|≤
      ((Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
        ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
        (step.L:ℝ)^(P+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*(n:ℝ)^P:=by
  intro S F f
  let B:ℝ:=(Real.exp (2*w)*actualOldNativeTUniformConstant432 J step.J κmin w*
      ((2+Real.exp 1)*(6+2*Real.pi))^P*(∑'z:ℤ,actualHistIntegerWeight432 z)^4/
      (step.L:ℝ)^(P+2))*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
  have hw:0<w:=hη.trans hηw
  have hC0:=actualOldNativeTUniformConstantNonnegative432 J step.J κmin w hmin
  have hB:0≤B:=by unfold B; positivity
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
  have hD:∀i≤n,|actualOldNatOrderedDifference432 P f i|≤B:=by
    intro i hi
    have he:actualOldNatOrderedDifference432 P f i=
        actualPhysicalFourierCoefficient (fun p=>actualOldTOrderedFineDiff432 (List.replicate P μ)
          (fun rr=>F rr p) (actualOldNativeLiftLine432 r μ i)) z a b:=by
      change actualOldNatOrderedDifference432 P
        (fun n=>(actualPhysicalScalarComplexCoeff432 (fun p=>F (actualOldNativeLiftLine432 r μ n) p a b) z).re) i=_
      rw [actualOldNativeRealFourierOrderedDifference432 _ z hI,
        actualOldNativeTLineDifference432]
      rfl
    rw [he]
    have hh:=actualOldNativeTUniformPhysicalFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs w η hη hηw hwU (List.replicate P μ) (by simpa using hP)
        (actualOldNativeLiftLine432 r μ i) z (hr i hi) a b
    simpa only [B,F,List.length_replicate] using hh
  exact actualOldNatNewtonRemainder432 P f n B hB hD

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalLineNewton432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTPhysicalLineNewton432
