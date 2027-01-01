import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldNativeSixPhysicalCorrectionPrice432
import ActualOldPhysicalDefectEnergyYoung432

/-! Exact receiver for the same literal registered cut physical input.
Uses the original six rows with masked/clipped carry and all fine/noise/
coarse/complement bases unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeRegisteredSixCorrectionPrice432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (g r:CC (RegisteredFace M.val)→ℝ):
    let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar W Q R
    (∀q,(∑j,|defectMatrix X.eval q j|)≤g q)→
    (∀q,|(X.Mᵀ*ᵥeAll X.eval) q-X.eval.coarse q|≤r q)→
    |(∑q,mismatchEnergy X.eval q)+(∑q,defectEnergy X.eval q)|
      ≤ (∑i,|carry X.eval i| *r i)+(∑i,(carry X.eval i)^2*g i)/2 := by
  dsimp only
  intro hg hr
  apply actualOldNativeSixCorrectionPrice432 _ g r hg
  intro q
  exact hr q

theorem actualOldNativeRegisteredSixEnergyLower432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (g r:CC (RegisteredFace M.val)→ℝ):
    let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar W Q R
    (∀q,(∑j,|defectMatrix X.eval q j|)≤g q)→
    (∀q,|(X.Mᵀ*ᵥeAll X.eval) q-X.eval.coarse q|≤r q)→
    (∑p,fineEnergy X.eval p)+(∑b,noiseEnergy X.eval b)+
      (∑q,coarseEnergy X.eval q)+(∑k,complementEnergy X.eval k)
      -(∑i,|carry X.eval i| *r i)-(∑i,(carry X.eval i)^2*g i)/2
    ≤ (∑p,fineBase X.eval p)+(∑b,noiseBase X.eval b)-(∑q,coarseBase X.eval q) := by
  dsimp only
  intro hg hr
  let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar W Q R
  have h := actualOldNativeRegisteredSixCorrectionPrice432 (N:=N) (M:=M)
    steps step row v U Ubar W Q R g r hg hr
  have hneg := neg_abs_le ((∑q,mismatchEnergy X.eval q)+(∑q,defectEnergy X.eval q))
  have hi := sixRows_identity X.eval
  change (∑p,fineEnergy X.eval p)+(∑b,noiseEnergy X.eval b)+
      (∑q,coarseEnergy X.eval q)+(∑k,complementEnergy X.eval k)
      -(∑i,|carry X.eval i| *r i)-(∑i,(carry X.eval i)^2*g i)/2
    ≤ (∑p,fineBase X.eval p)+(∑b,noiseBase X.eval b)-(∑q,coarseBase X.eval q)
  change |(∑q,mismatchEnergy X.eval q)+(∑q,defectEnergy X.eval q)|
    ≤ (∑i,|carry X.eval i| *r i)+(∑i,(carry X.eval i)^2*g i)/2 at h
  linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredSixCorrectionPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredSixEnergyLower432
