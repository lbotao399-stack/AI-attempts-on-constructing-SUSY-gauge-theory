import ActualOldNativeA0StoredCarrySeam432
import ActualOldNativeA0CurlLiftPrice432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance phaseReadN:NeZero N.val:=⟨N.ne_zero⟩
local instance phaseReadM:NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeA0UnrestrictedCoeff432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r z:LiftVector)(i k:Fin 4):ℝ:=
  actualPhysicalFourierCoefficient
    (fun p=>actualA0ComplexCellSymbol432 S step r (fun j=>(p j:ℂ))) z i k
theorem actualOldNativeA0RegisteredCoeff432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (x:Site N.val)(z:LiftVector)(i k:Fin 4):
    actualOldNativeA0UnrestrictedCoeff432 S step
      (actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)) z i k =
    actualA0LiteralCenteredPhysicalCoeff432 S step (actualA0OriginalNativeRegisteredResidue432 step x) i k z:=by
  unfold actualOldNativeA0UnrestrictedCoeff432 actualA0LiteralCenteredPhysicalCoeff432
  simp_rw [actualOldNativeA0PhysicalCellRestrict432]
theorem actualOldNativeA0CoarseShiftCoeff432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r z:LiftVector)(a i k:Fin 4):
    actualOldNativeA0UnrestrictedCoeff432 S step (r+Pi.single a (step.L:ℤ)) z i k =
      actualOldNativeA0UnrestrictedCoeff432 S step r (z-Pi.single a 1) i k:=by
  let F:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    actualA0ComplexCellSymbol432 S step (r+Pi.single a (step.L:ℤ)) (fun j=>(p j:ℂ)) i k
  let G:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p (z-Pi.single a 1):ℂ))*
    actualA0ComplexCellSymbol432 S step r (fun j=>(p j:ℂ)) i k
  have hFG:F=G:=by
    funext p
    dsimp only [F,G]
    rw [actualOldA0CellSymbolCoarseShift432 S step (fun j=>(p j:ℂ)) a r,actualOldNativeA0CurlPhaseShift432]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  exact congrArg (fun f:Momentum→ℂ=>((((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫ p in physicalMomentumBox,f p).re)) hFG
theorem actualOldNativeA0StoredAdvanceCoeff432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (hn:N.val=step.L*M.val)(x:Site N.val)(z:LiftVector)(a i k:Fin 4):
    actualOldNativeA0UnrestrictedCoeff432 S step
      (actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)+Pi.single a 1) z i k =
    actualA0LiteralCenteredPhysicalCoeff432 S step (actualA0OriginalNativeRegisteredResidue432 step (advance x a))
      i k (z-actualOldNativeA0DigitCarry432 step x a):=by
  rw [actualOldNativeA0CenteredAdvanceLift432 step hn x a]
  rw [actualOldNativeA0CarryOne432]
  by_cases h:(actualA0OriginalNativeRegisteredResidue432 step x a).val+1=step.L
  · simp only [h,if_true]
    have he:(step.L:ℤ) • (Pi.single a (1:ℤ):LiftVector)=Pi.single a (step.L:ℤ):=by
      funext k
      by_cases hk:k=a
      · subst k; simp
      · simp [Pi.single_apply,hk]
    rw [he,actualOldNativeA0CoarseShiftCoeff432,actualOldNativeA0RegisteredCoeff432]
  · simp only [h,if_false,smul_zero,add_zero,sub_zero]
    exact actualOldNativeA0RegisteredCoeff432 S step (advance x a) z i k
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0RegisteredCoeff432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0CoarseShiftCoeff432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0StoredAdvanceCoeff432
