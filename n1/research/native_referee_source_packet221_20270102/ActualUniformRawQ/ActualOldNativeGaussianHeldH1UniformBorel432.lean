import ActualOldNativeHeldRawFieldBorel432
import ActualOldNativeRawUniformPredictorLikelihoodBorel432
import ActualOldNativeRawReverseLikelihoodBorel432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
open XuGap.Sprint19
variable {ι Rrow:Type}[Fintype ι][DecidableEq ι][Fintype Rrow]
variable (w:XuGap.Sprint19.Windows ι (Link N.val×Fin 3))
variable (Aphys:XuGap.Sprint19.Rows (Link N.val×Fin 3) Rrow)
variable (gphys:ℝ)(Uref UF:Config N.val)(frozen:Link N.val→Bool)
theorem actualOldNativeGaussianHeldH1UniformBorel432
    (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hThreshold:δF≤actualOldNativeUniformDeltaF432)(l:Site M.val×Option (Fin 4)):
    Measurable (fun z:ι→ℝ=>actualOldNativeRawReverseLikelihood432 G
      (actualHeldNativeField w Aphys gphys Uref UF frozen z) a β l):=by
  have hLike:Measurable (fun U:Config N.val=>actualOldNativeRawReverseLikelihood432 G U a β l):=
    (actualOldNativeRawUniformPredictorLikelihoodBorel432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn a β hδQ hδF hThreshold).2 l
  exact hLike.comp (actualOldNativeHeldRawFieldBorel432 w Aphys gphys Uref UF frozen)
#print axioms actualOldNativeGaussianHeldH1UniformBorel432
end
end Step17Source.Occupied.Marked
