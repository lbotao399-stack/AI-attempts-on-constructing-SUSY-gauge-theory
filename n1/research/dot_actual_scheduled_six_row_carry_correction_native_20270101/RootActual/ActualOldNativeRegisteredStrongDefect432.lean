import ActualOldNativeSelectedRemainingLiteralCaps432
import ActualOldNativeSelectedCutRowLiteral432
import ActualOldNativeStrongDefectRowPrice432

/-! The actual physical strong/rough row crude defect. No weak field,
no flat Gram, and no artificial cross-scale term. -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "K" => RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "M0" => actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
local notation "N0" => actualOldUncutFlatN432 (M:=M) steps step row
variable (η Kf Kn Kcomp δ:ℝ)
local notation "G" => actualOldNativeLiftGeom432 η
local notation "Df" => actualOldWeakMixedCap432 η Kf δ step.L Rf
local notation "Dn" => actualOldWeakSameCap432 η Kn δ Rc
local notation "Dk" => actualOldWeakSameCap432 η Kcomp δ Rc
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "Nsym" => restrictActualRealMomentum (actualOrdinaryN S step row)

theorem actualOldNativeRegisteredStrongDefect432
    (hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)(hKc:0≤Kcomp)
    (hMf:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      Kf/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hMn:∀z a b,|actualPhysicalFourierCoefficient Mn z a b|≤Kn*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hN:∀z a b,|actualPhysicalFourierCoefficient Nsym z a b|≤Kcomp*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hNM:N.val=step.L*M.val)(q:CC C):
    ∑j,|defectMatrix (X).eval q j|≤1+G^2*(1296*Kf^2+432*Kn^2+1728*Kcomp^2):=by
  let Cf:=36*Kf*(step.L:ℝ)^2*G
  let Rf0:=36*(Kf/(step.L:ℝ)^2)*G
  let Cn:=12*Kn*G
  let Rn0:=36*Kn*G
  let Ck:=48*Kcomp*G
  let Rk0:=36*Kcomp*G
  have hCf:=actualOldNativeSelectedMfColLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf
    hη hKf hMf hNM q
  have hCn:=actualOldNativeSelectedNoiseCutColLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L) q
  have hCk:∑p:K,|(X).N p q|≤Ck:=by
    have hh:=actualOldNativeSameCutColumnCap432 Nsym η Kcomp hη hKc hN W (R/step.L) q.1.1
      (registeredDoubledFace q.1.2 q.2.1) q.2.2
    calc
      _≤(3*(Fintype.card HistComplement:ℝ)*Kcomp)*G:=hh
      _=Ck:=by rw [show Fintype.card HistComplement=16 by decide];norm_num [Ck]
  have hRf:=fun p:FC F=>actualOldNativeSelectedMfCutRowLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf hη hKf hMf p
  have hRn:=fun p:BC B=>actualOldNativeSelectedSameCutRowLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L) p.1.1 p.1.2 p.2
  have hRk:=fun p:K=>actualOldNativeSelectedSameCutRowLiteral432 (M:=M) Nsym η Kcomp hη hKc hN W (R/step.L) p.1 p.2.1 p.2.2
  calc
    _≤1+Cf*Rf0+Cn*Rn0+Ck*Rk0:=actualOldNativeStrongSplitDefectCap432 (X).M (X).N q
      Cf Rf0 Cn Rn0 Ck Rk0
      (by dsimp [Rf0,actualOldNativeLiftGeom432];positivity)
      (by dsimp [Rn0,actualOldNativeLiftGeom432];positivity)
      (by dsimp [Rk0,actualOldNativeLiftGeom432];positivity)
      hCf hCn hCk hRf hRn hRk
    _=_:=by
      have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
      dsimp [Cf,Rf0,Cn,Rn0,Ck,Rk0]
      field_simp [hL] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredStrongDefect432
