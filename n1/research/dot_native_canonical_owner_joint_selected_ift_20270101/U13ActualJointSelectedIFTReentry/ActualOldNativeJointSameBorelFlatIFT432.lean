import ActualOldNativeSameBorelFrameContinuousAtFlatSplit432
import ActualOldNativeJointBasedFrameIFT432
import ActualOldNativeChosenLogUniformH432
/-! The actual physical Borel-selected frame at identity is the
restriction of the true joint local smooth IFT branch. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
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
def actualOldNativePhysicalBasedBank432 (y:Site M.val)(U:Config N.val):ActualOldBasedMatrixBank432 I:=
  fun i j o=>actualFramePairMatrix U (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) 0 i j o

theorem actualOldNativePhysicalBasedBankContinuous432 (y:Site M.val):
    Continuous (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y):=by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  apply continuous_pi; intro o
  have hc:Continuous (fun U:Config N.val=>fundamental (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)):=
    actualOldCompactFundamentalContinuous432.comp (actualOldCompactBasedPairContinuous432 _ _ _ _ _ _)
  apply continuous_pi; intro k
  apply continuous_pi; intro l
  simpa [actualOldNativePhysicalBasedBank432,actualOldOrderedCompactBasedPair432,actualFramePairMatrix,
    fund_mul,actualFramePathGroupRead432] using hc.matrix_elem k l

theorem actualOldNativePhysicalBasedBankFlat432 (y:Site M.val):
    actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y (fun _=>1)=actualOldBasedFlatBank432 (I:=I):=by
  funext i j o k l
  have h:=actualFramePairMatrixFlatZero432
    (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) (0:ActualFrameInput N.val) i j o
  simpa only [actualOldNativePhysicalBasedBank432,smul_zero,actualOldBasedFlatBank432] using congrArg (fun A:Mat2=>A k l) h
include axialDecode member decode δF δQ Cn in
theorem actualOldNativeRawSiteOKEventuallyFlat432 (y:Site M.val)(hδ:0<δF):
    ∀ᶠ U:Config N.val in 𝓝 (fun _=>1),rawSiteOK432 G U y:=by
  have hp:∀ᶠ U:Config N.val in 𝓝 (fun _=>1), ∀σ:FrameOrder,∀i j o,
    chord (actualOldOrderedCompactBasedPair432 U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift σ) i j o)<δF:=by
    rw [Filter.eventually_all]
    intro σ
    exact actualOldNativeBasedChordEventuallySmall432 (hNM:=hNM) T y σ δF hδ
  filter_upwards [hp] with U hU
  intro i j o σ
  rw [←actualOldNativeRawBasedPairRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y i j o σ]
  exact hU σ i j o
include axialDecode member decode δF δQ Cn in
theorem actualOldNativeJointSameBorelFlatIFT432 (y:Site M.val)(hδ:0<δF)
    (hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    ∃ψ:ActualOldBasedMatrixBank432 I→FrameVec I,
      ψ actualOldBasedFlatBank432=0∧ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432∧
      (∀ᶠ U:Config N.val in 𝓝 (fun _=>1),
        ψ (actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y U)=
          actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y):=by
  let U0:Config N.val:=fun _=>1
  let F:=actualOldNativePhysicalBasedBank432 (hNM:=hNM) T y
  let z:=fun U:Config N.val=>actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U y
  have hF:F U0=actualOldBasedFlatBank432:=actualOldNativePhysicalBasedBankFlat432 (hNM:=hNM) T y
  have hz:z U0=0:=actualOldNativeSameBorelFlatFrameZero432 (hNM:=hNM) T y
  have hOK:=actualOldNativeRawSiteOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hY:∀ᶠ U in 𝓝 U0,actualOldBasedFrameY432 (F U) (z U)=0:=by
    filter_upwards [hOK] with U hU
    let B:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T y
    have hh:=actualOldNativeChosenLogUniformH432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y
      hδ.le hsmall hU (B.h U) (B.c (B.h U)) (B.hmin U) (B.cmin (B.h U))
    change actualOldBasedFrameY432 (F U) (z U)=0
    rw [show actualOldBasedFrameY432 (F U) (z U)=actualFrameY U
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) 0 (z U) from
      actualOldBasedFrameYPhysical432 _ _ _ _ _]
    exact hh.2.1
  have hY0:=hY.self_of_nhds
  rw [hF,hz] at hY0
  have hH:IsUnit (actualOldBasedJacobian432 (actualOldBasedFlatBank432 (I:=I)) 0).det:=by
    apply actualOldFrameH0CloseIsUnit432
    rw [actualOldBasedFlatJacobianEqH0432,sub_self,norm_zero];norm_num
  obtain ⟨ψ,hψ,hSmooth,_,hUniq⟩:=actualOldNativeJointBasedFrameIFT432 _ _ hY0 hH
  refine ⟨ψ,hψ,hSmooth,?_⟩
  have hFc:ContinuousAt F U0:=(actualOldNativePhysicalBasedBankContinuous432 (hNM:=hNM) T y).continuousAt
  have hzc:ContinuousAt z U0:=actualOldNativeSameBorelFrameContinuousAtFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
  have hBoth:Tendsto (fun U=>(F U,z U)) (𝓝 U0) (𝓝 (actualOldBasedFlatBank432,0)):=by
    rw [←hF,←hz];exact hFc.prodMk hzc
  filter_upwards [hBoth.eventually hUniq,hY] with U hu hy
  exact hu.mp hy
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalBasedBankContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalBasedBankFlat432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteOKEventuallyFlat432
#print axioms Step17Source.Occupied.Marked.actualOldNativeJointSameBorelFlatIFT432
