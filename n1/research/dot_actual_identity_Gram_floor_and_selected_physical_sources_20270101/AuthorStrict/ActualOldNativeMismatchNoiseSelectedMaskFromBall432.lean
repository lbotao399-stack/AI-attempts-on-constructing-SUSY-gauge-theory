import ActualOldNativeMismatchNoiseBall432
import ActualOldNativeRawWeakGaugeSelectedMask432
import ActualOldNativeRawWeakSiteParent432
noncomputable section
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualNativeCurvatureChord851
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
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
variable (a:RawSite M.val→TagA)(b:Link M.val→TagB)(R:ℕ)
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "FW(" q "," D ")" =>actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D
local notation "CW(" q "," D ")" =>actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D


/-- Every original nonzero noise-row coefficient supported by the actual
weak ball uses the exact successful physical predictor branch. In particular,
the selected physical DQ bank can be read there without a separate mask
assumption. -/
theorem actualOldNativeMismatchNoiseSelectedMaskFromBall432
    (q:CC C)(D K:ℕ)(hD:3*(R/step.L)+4*(K/step.L)+10≤D)(hL:step.L≤K)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (p:BC B)(hp:(X).M (.inr p) q≠0)
    (g:RawSite N.val→SU2)(δ:ℝ)(hδ:0≤δ)(hsmall:25*(K:ℝ)*δ<1)
    (hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (hWeak:∀f∈FW(q,D),chord (actualOldLocalGaugeField432 g U f)≤δ):
    rawSiteOK432 G U p.1.1∧rawSiteOK432 G U (advance p.1.1 p.1.2)∧rawBondOK432 G U a p.1:=by
  obtain ⟨hPR,hRR,hSR,_⟩:=actualOldNativeMismatchNoiseReadFromBall432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn hδQ steps row v U Ubar W a b R q D K hD hL hLift hPair hRoot p hp
  exact actualOldNativeRawWeakGaugeSelectedMask432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g U a hδQ p.1 K δ hδ hsmall hpassF hpassQ hδF hF hL
    (fun y hy i j o=>hPair i j o) (fun y hy i o=>hRoot i o)
    (fun y hy i j o f hf=>hWeak f (hPR y hy i j o f hf))
    (fun y hy i o f hf=>hWeak f (hRR y hy i o f hf))
    (fun j f hf=>hWeak f (hSR j f hf))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchNoiseSelectedMaskFromBall432
