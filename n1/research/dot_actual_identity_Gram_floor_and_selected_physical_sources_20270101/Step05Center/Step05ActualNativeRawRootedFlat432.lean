import Step05ActualNativeRawRootedPhysicalSmooth432
import ActualOldNativeChosenLogBasedMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432
import Step05ActualOriginalProtectedRootSmoothCore432


/-! Actual chosen compact log branch on complete inserted
physical input, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
multivariate smoothness is on the original stored-link input. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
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
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

theorem rawTopSignedTransportFlat432 {n:ℕ}[NeZero n](x:Site n)(p:List Step):
    signedTransport (fun _=>1) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [signedTransport,ih]
    cases s <;> simp [stepUnit]

theorem actualOldNativeRawFlatSiteOK432(hδ:0<δF):
    rawSiteOK432 G (fun _=>1) y:=by
  intro i j o ord
  have hz:chord (1:SU2)=0:=by rw [chord,traceReal_eq,fund_one];norm_num
  simpa [rawRoot432,rawPair432,rawTopSignedTransportFlat432,hz,actualOldNativeRawSharedSiteGeometry432] using hδ

theorem actualOldNativeRawRootedFlat432(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(i:I):
    rawRootedMin432 G (fun _=>1) y i=1:=by
  have hOK:=actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hspec:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hspec.2.2.1 δF hδ.le hsmall
  have hu:=actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (fun _=>1) y hδ.le actualOldNativeRawBorelUniformRadius432 hερ hsm hBρ hBπ (hspec.2.2.2 I) hOK
  have hcost:∀q:I→SU2,totalCost (rawPair432 G (fun _=>1) y) (actualOldUniformReference432 FrameOrder) (fun _=>1)≤
      totalCost (rawPair432 G (fun _=>1) y) (actualOldUniformReference432 FrameOrder) q:=by
    intro q
    have hz:chord (1:SU2)=0:=by rw [chord,traceReal_eq,fund_one];norm_num
    unfold totalCost pairCost
    simp only [rawPair432,rawTopSignedTransportFlat432,one_mul,mul_one,inv_one,hz,zero_pow (by decide:2≠0),mul_zero,Finset.sum_const_zero]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro o _
    unfold actualOldUniformReference432
    positivity
  have he:=hu (rawRootedMin432 G (fun _=>1) y) (fun _=>1)
    (rawRootedMinRoot432 G (fun _=>1) y) rfl (rawRootedMinCost432 G (fun _=>1) y) hcost
  exact congrFun he i

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopSignedTransportFlat432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFlatSiteOK432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawRootedFlat432
