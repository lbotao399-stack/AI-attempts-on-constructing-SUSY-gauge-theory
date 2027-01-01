import ActualOldNativeMismatchNoiseBall432
import ActualOldNativeScheduledRawMismatchContour432
import ActualOldNativeDefectTightWeakBall432
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:RawSite M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
local notation "row" => actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
variable (a:RawSite M.val→TagA)(b:Link M.val→TagB)(R Rf Rc:ℕ)
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "C" => RegisteredFace M.val
local notation "FW(" q "," D ")" =>actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D
local notation "CW(" q "," D ")" =>actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D

/-- Literal selected raw/copy/held local physical weak ball generates the
complete numeric mismatch read receipts on the actual old retained cut.
Coarse ball coordinates, actual mixed native parent and true read supports. -/
theorem actualOldNativeMismatchReadFromBall432
    (q:CC C)(Dball K:ℕ)(hD:3*(R/step.L)+4*(K/step.L)+10≤Dball)(hL:step.L≤K)
    (hRf:Rf≤R)(hRc:Rc≤R/step.L)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (δ:ℝ)(hFine:∀e∈FW(q,Dball),chord (U e)≤δ)
    (hCopy:∀e∈FW(q,Dball),chord (Ubar e)≤δ)
    (hHeld:∀e∈CW(q,Dball),chord (W e)≤δ):
    ActualOldNativeMismatchReadReceipts432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      J steps κmin D v U Ubar W a b hδQ R Rf Rc (FW(q,Dball)) (CW(q,Dball)) δ q:=by
  have hLR:R/step.L≤R:=Nat.div_le_self _ _
  have hfr:Rf/step.L≤R/step.L:=Nat.div_le_div_right hRf
  have hDef:=actualOldDefectReadGeometryFromWeakBall432 step steps row v U Ubar W Q R Rf Rc
    hNM hRf hRc q Dball (by omega) (by omega) δ hCopy hHeld
  have hf:=actualOldNativeMismatchFineReadFromBall432 steps step row v U Ubar W Q R Rf hNM q Dball (by omega) hRf
  have hc:=actualOldNativeMismatchCoarseReadFromBall432 steps step row v U Ubar W Q R Rc q Dball (by omega) hRc
  have hn:=actualOldNativeMismatchNoiseReadFromBall432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ steps row
    v U Ubar W a b R q Dball K hD hL hLift hPair hRoot
  exact ⟨hFine,hHeld,hDef.fineCol,hDef.coarseCol,
    fun p hp=>(hf p hp).1,
    fun p hp=>(hf p hp).2.1,
    fun p hp=>(hf p hp).2.2,
    hc.1,hc.2.1,hc.2.2,
    fun p hp=>(hn p hp).1,
    fun p hp=>(hn p hp).2.1,
    fun p hp=>(hn p hp).2.2.1,
    fun p hp=>(hn p hp).2.2.2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchReadFromBall432
