import ActualOldNativeInputRoughMismatch432
import ActualOldNativeRegisteredMColumnCaps432
import ActualOldNativeRegisteredE1GlobalContour432
import ActualOldNativeSameCutRowCap432

/-! Actual registered rough mismatch, using only true compact field and
absolute contour mass. No local weak read or normalization premise. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "O"=>actualOrdinaryPoleStep S step
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Ell"=>restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
local notation "Ellc"=>restrictActualRealMomentum (actualEllSymbol O row.σout row.cdout row.outRoot)
local notation "Mn"=>restrictActualRealMomentum (actualOrdinaryMn S step row)
variable (η Kf Kn Ke Kec:ℝ)

def actualOldNativeRegisteredRoughMismatchCap432 (step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(η Kf Kn Ke Kec:ℝ):ℝ:=
  actualOldNativeMColCap432 step.L η Kf Kn *
    (Real.sqrt row.cdfine+actualOldNativeFineEllCap432 η Ke+Real.sqrt step.κ)
    + (Real.sqrt row.cdout+actualOldNativeFineEllCap432 η Kec)

theorem actualOldNativeRegisteredRoughMismatchContour432
    (hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)(hKe:0≤Ke)(hKec:0≤Kec)
    (hMf:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      Kf/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hMn:∀z a b,|actualPhysicalFourierCoefficient Mn z a b|≤Kn*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hEf:∀z a b,|actualPhysicalFourierCoefficient Ell z a b|≤Ke*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hEc:∀z a b,|actualPhysicalFourierCoefficient Ellc z a b|≤Kec*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hNM:N.val=step.L*M.val)(q:CC C):
    |((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q|
      ≤actualOldNativeRegisteredRoughMismatchCap432 step row η Kf Kn Ke Kec := by
  have hf:=actualOldNativeSelectedMfColLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf hη hKf hMf hNM q
  have hn:=actualOldNativeSelectedNoiseCutColLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L) q
  have hcol:(∑p,|(X).M p q|)≤actualOldNativeMColCap432 step.L η Kf Kn:=by
    rw [Fintype.sum_sum_type];exact add_le_add hf hn
  have hRowF:∀i:F×Fin 3,(∑j:F×Fin 3,|(X).ell i j|)≤actualOldNativeFineEllCap432 η Ke:=by
    intro i
    have h:=actualOldNativeSameCutRowCap432 Ell η Ke hη hKe hEf U R i.1.1 i.1.2 i.2
    simpa [Fintype.sum_prod_type,registeredOrdinaryInput,actualOldNativeFineEllCap432] using h
  have hRowC:∀i:C×Fin 3,(∑j:C×Fin 3,|(X).ellc i j|)≤actualOldNativeFineEllCap432 η Kec:=by
    intro i
    have h:=actualOldNativeSameCutRowCap432 Ellc η Kec hη hKec hEc W (R/step.L) i.1.1 i.1.2 i.2
    simpa [Fintype.sum_prod_type,registeredOrdinaryInput,registeredOutEll,actualOldNativeFineEllCap432] using h
  have hG:0≤actualOldNativeLiftGeom432 η:=by unfold actualOldNativeLiftGeom432;positivity
  have hEF:0≤actualOldNativeFineEllCap432 η Ke:=by unfold actualOldNativeFineEllCap432;positivity
  have hEC:0≤actualOldNativeFineEllCap432 η Kec:=by unfold actualOldNativeFineEllCap432;positivity
  exact actualOldNativeInputRoughMismatch432 (X) (actualOldNativeFineEllCap432 η Ke)
    (actualOldNativeFineEllCap432 η Kec) (actualOldNativeMColCap432 step.L η Kf Kn)
    hEF hEC hRowF hRowC q hcol

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredRoughMismatchContour432
