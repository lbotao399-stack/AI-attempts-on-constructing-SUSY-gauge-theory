import ActualOldNativeSelectedRemainingLiteralCaps432
noncomputable section
set_option maxHeartbeats 600000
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
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "M0" => actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
variable (η Kf Kn δ:ℝ)
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
def actualOldNativeMColCap432(L:ℕ)(η Kf Kn:ℝ):ℝ:=
    36*Kf*(L:ℝ)^2*actualOldNativeLiftGeom432 η+12*Kn*actualOldNativeLiftGeom432 η
def actualOldNativeMColDiffCap432(L Rf Rc:ℕ)(η Kf Kn δ:ℝ):ℝ:=
    36*(L:ℝ)^4*actualOldWeakMixedCap432 η Kf δ L Rf+12*actualOldWeakSameCap432 η Kn δ Rc

theorem actualOldNativeRegisteredMColumnCaps432
    (hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)
    (hMf:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤Kf/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hMn:∀z a b,|actualPhysicalFourierCoefficient Mn z a b|≤Kn*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (hNM:N.val=step.L*M.val)(hrf:Rf≤R)(hrc:Rc≤R/step.L)(hδ:0≤δ)
    (q:CC (RegisteredFace M.val))
    (hF:actualOldPhysicalMixedColWeak432 step Ubar Rf δ q.1.1)
    (hC:actualOldPhysicalSameColWeak432 W Rc δ q.1.1):
    (∑p,|(X).M p q|)≤actualOldNativeMColCap432 step.L η Kf Kn ∧
    (∑p,|(X).M p q-M0 p q|)≤actualOldNativeMColDiffCap432 step.L Rf Rc η Kf Kn δ:=by
  have hf:=actualOldNativeSelectedMfColLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf
    hη hKf hMf hNM q
  have hn:=actualOldNativeSelectedNoiseCutColLiteral432 Mn η Kn hη hKn hMn W (R/step.L) q
  have hdf:=actualOldNativeSelectedMfWeakColLiteral432 (N:=N) (M:=M) S step row Ubar R Rf δ η Kf
    hη hKf hMf hNM hrf hδ q hF
  have hdn:=actualOldNativeSelectedNoiseWeakColLiteral432 Mn η Kn hη hKn hMn W (R/step.L)
    Rc hrc δ hδ q hC
  constructor
  · rw [Fintype.sum_sum_type]
    exact add_le_add hf hn
  · rw [Fintype.sum_sum_type]
    exact add_le_add hdf hdn
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMColumnCaps432
