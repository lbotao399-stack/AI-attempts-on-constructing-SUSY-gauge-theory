import ActualOldNativeSameTagEmptyFlatGram432
import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeSelectedGramBindingUnified432
import ActualOldNativeHeldTreeOneUnified432

/-! Literal original §11.4 same-tag empty-Σ flat reference
matrix, using the original selected A producer at V=1. The same
T topology/order/shared member is used; its frame bank is refitted
by actualOldNativeAffineChosenTable at signed copied V=1, not the
interacting numerical z. There are no frozen links in the empty
seed frame. No independent fit or selected covariance. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.Sprint19
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualOldNativeAffineChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (tag:Site M.val→FrameOrder)(r:ℝ)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "tree" => actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
theorem actualOldNativeSameTagEmptyFlatGramTagIndependent432
    (a':Site M.val→TagA)(b':Link M.val→TagB):
    actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen=
    actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a' b' hδQ steps row v cut tag r dchart cfrozen χfrozen:=by
  have hL:∀rr q,
      (actualOldNativeSameTagEmptyFlatRows432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen).L rr q=
      (actualOldNativeSameTagEmptyFlatRows432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a' b' hδQ steps row v cut tag r dchart cfrozen χfrozen).L rr q:=by
    intro rr q
    simp only [actualOldNativeSameTagEmptyFlatRows432,actualOldNativeAllChannelCanonicalSelectedRows432,
      actualOldNativeAllChannelSelectedAffineRows432,actualOldNativeAllChannelRawL432,
      actualOldNativeAllChannelCopiedInput432,registeredOrdinaryInput]
  unfold actualOldNativeSameTagEmptyFlatGram432 fullSelectedGram
  funext x y
  simp only [Windows.coeff,hL]
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeSameTagEmptyFlatGramTagIndependent432
