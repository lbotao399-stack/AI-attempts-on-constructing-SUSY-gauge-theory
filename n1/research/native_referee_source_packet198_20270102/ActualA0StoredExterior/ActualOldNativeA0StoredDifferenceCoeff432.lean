import ActualOldNativeA0StoredAdvanceAction432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped BigOperators Matrix
theorem actualOldNativeA0UnrestrictedCoeffIntegrable432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)(r z:LiftVector)(i k:Fin 4):
    IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualA0ComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r (fun j=>(p j:ℂ)) i k) physicalMomentumBox:=by
  let f:HistMomentum→ℂ:=fun p=>actualA0ComplexCellSymbol432 (actualOldDiagonalHistory432 steps) step r p i k
  have hD:DifferentiableOn ℂ f (actualHistoryComplexBox432 w):=by
    intro p hp
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
      (actualOldNativeA0UniformCellAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU p hp r) i) k).differentiableAt.differentiableWithinAt
  exact actualOldNativeFourierIntegrable432 f w hw hD z
theorem actualOldNativeA0DifferenceCoeffEq432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r z:LiftVector)(a i k:Fin 4)
    (h0:IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualA0ComplexCellSymbol432 S step r (fun j=>(p j:ℂ)) i k) physicalMomentumBox)
    (h1:IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualA0ComplexCellSymbol432 S step (r+Pi.single a 1) (fun j=>(p j:ℂ)) i k) physicalMomentumBox):
    actualOldNativeA0UnrestrictedCoeff432 S step (r+Pi.single a 1) z i k-
      actualOldNativeA0UnrestrictedCoeff432 S step r z i k=
    actualOldNativeA0CurlDiffCoeff432 S step r z a i k:=by
  let F:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    actualA0ComplexCellSymbol432 S step (r+Pi.single a 1) (fun j=>(p j:ℂ)) i k
  let G:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    actualA0ComplexCellSymbol432 S step r (fun j=>(p j:ℂ)) i k
  let D:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    actualOldNativeA0CurlDiffScalar432 S step r a i k (fun j=>(p j:ℂ))
  have he:D=fun p=>F p-G p:=by
    funext p
    dsimp only [D,F,G]
    simp only [actualOldNativeA0CurlDiffScalar432,actualOldA0OrderedFineDiff432,actualOldA0FineDiff432,
      actualOldFineShift432,Matrix.sub_apply,mul_sub]
  let C:ℂ:=((1/(2*Real.pi)^4:ℝ):ℂ)
  change (C*∫p in physicalMomentumBox,F p).re-(C*∫p in physicalMomentumBox,G p).re=(C*∫p in physicalMomentumBox,D p).re
  have hI:(∫p in physicalMomentumBox,D p)=(∫p in physicalMomentumBox,F p)-(∫p in physicalMomentumBox,G p):=by
    rw [he]
    exact integral_sub (show Integrable F (volume.restrict physicalMomentumBox) from h1) (show Integrable G (volume.restrict physicalMomentumBox) from h0)
  rw [hI,mul_sub,Complex.sub_re]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0UnrestrictedCoeffIntegrable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0DifferenceCoeffEq432
