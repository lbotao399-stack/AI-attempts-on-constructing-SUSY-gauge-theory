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
def actualOldNativeEmptySeedSites432 : Empty→Finset (NativeSite M.val):=Empty.elim
theorem actualOldNativeEmptyFrozenFalse432 (L:ℕ)(r:ℝ)(tree:Link N.val→Bool)(e:Link N.val):
    actualFrozenLink (actualOldNativeEmptySeedSites432 (M:=M)) L r tree e=false:=by
  simp [actualFrozenLink,actualOldNativeEmptySeedSites432]
theorem actualOldNativeEmptyActiveExactlyNonTree432(L:ℕ)(r:ℝ)(tree:Link N.val→Bool)(e:Link N.val):
    actualActiveLink (actualOldNativeEmptySeedSites432 (M:=M)) L r tree e= !tree e:=by
  simp [actualActiveLink,actualOldNativeEmptyFrozenFalse432]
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
/-- Identical original selected A constructor, flat output and
empty seed geometry. The original same Borel frame fit is recomputed
at the flat signed copied input. -/
def actualOldNativeSameTagEmptyFlatRows432:
    Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M):=
  actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T (1:Config M.val) axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut (actualOldNativeEmptySeedSites432 (M:=M)) r tag
    (1:Config N.val) dchart cfrozen χfrozen
def actualOldNativeSameTagEmptyFlatGram432:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ:=
  fullSelectedGram (actualOldOrdinaryNativeWindows432 N M step.L (actualOldNativeEmptySeedSites432 (M:=M)) r tree)
    (actualOldNativeSameTagEmptyFlatRows432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen)
theorem actualOldNativeSameTagEmptyFlatActive432(e:Link N.val)(c:Fin 3):
    (e,c)∈actualOldOrdinaryActiveCols432 N M step.L (actualOldNativeEmptySeedSites432 (M:=M)) r tree↔
      tree e=false:=by
  simp [actualOldOrdinaryActiveCols432,actualOldNativeEmptyActiveExactlyNonTree432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeEmptyFrozenFalse432
#print axioms Step17Source.Occupied.Marked.actualOldNativeEmptyActiveExactlyNonTree432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameTagEmptyFlatActive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameTagEmptyFlatGram432

