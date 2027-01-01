import ActualOldNativeA0UniformContourDelta432

/-! Actual original centered A0 literal coefficient absolute mass
from the native B1 before-L contour leaf, with no compactness-based
replacement or unrelated history. Same exact physical coefficient.
Only original admitted adjacent step parameters. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem rawTopNativeA0AdmittedCoeffAbs432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (r:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:Fin 4):
    Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias (actualOldDiagonalHistory432 steps) step
        (fun k=>(q k:ℂ)) l) r) z i j|):=by
  let w:=actualOldNativeA0UniformWidth432 J step.J κmin
  let η:=w/2
  have hw:0<w:=actualOldNativeA0UniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  have hη:0<η:=by dsimp [η];positivity
  have hηw:η<w:=by dsimp [η];linarith
  let C:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
      (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)
  have hs:Summable (fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
    have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-η))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
    convert h using 1
    funext z
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ (hs.mul_left C)
  intro z
  have h:=actualOldNativeA0UniformLiteralFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs w η hη hηw le_rfl [] (by simpa using (show 2≤step.J by omega)) r z hr i j
  simpa [actualOldA0OrderedFineDiff432,C] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedCoeffAbs432
