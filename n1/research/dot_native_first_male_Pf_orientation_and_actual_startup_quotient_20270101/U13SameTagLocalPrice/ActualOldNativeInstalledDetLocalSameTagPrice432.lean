import ActualOldNativeSameTagEmptyFlatGramFloor432
import ActualOldNativeInstalledDetLocalPrice432
import ActualOldNativeSelectedFloorUniformConstants432
import ActualOldNativeSameTagEmptyFlatGram432
import ActualOldNativeAllChannelCanonicalFloorFromWeakBallUniform432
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualGeneratedAffineMask851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualSelectedGramWindowBinding851 XuGap.Sprint19
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
open MeasureTheory Set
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


variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (sites:Seed→Finset (NativeSite M.val))
variable (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) R)
theorem actualOldNativeInstalledDetLocalSameTagPrice432
    (P:ℕ)(hcd:0<row.cdfine)(hκ:0<step.κ)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hQ:0<δQ)
    (hLift:∀i k,|(T actualOldNativeAffineIdentityChannel432).lift i k|≤(P:ℤ))
    (hPeriod:2*(5*step.L+12*P)+1<N.val)
    (hmem:∀e d,member e (decode e d)=(T actualOldNativeAffineIdentityChannel432).member d)
    (hA:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M step.L sites r tree) A-
      actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ•
        (1:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)).PosSemidef)
    (e:Link N.val):
    |actualOldNativeDetLocalPairNegativeLog432 step.L r
        (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M step.L sites r tree) A)
        (actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen) e|≤
      ∑c:Fin 3,(1/2:ℝ)*((∑i:actualOldNativeDetWindowPatch432 step.L r (e,c),
        ∑j:actualOldNativeDetWindowPatch432 step.L r (e,c),
          |(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M step.L sites r tree) A-
             actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen) i.val j.val|)/
        actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ):=by
  have hFlat:=actualOldNativeSameTagEmptyFlatGramFloor432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
    P hcd hκ hF hFs hQ hLift hPeriod hmem
  have hm:= (actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).1
  exact actualOldNativeDetLocalPairPrice432 step.L r _ _ _ hm hA hFlat e
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledDetLocalSameTagPrice432
