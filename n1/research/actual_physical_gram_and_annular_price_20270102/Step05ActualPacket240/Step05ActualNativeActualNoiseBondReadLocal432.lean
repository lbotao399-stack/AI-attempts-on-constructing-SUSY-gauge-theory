import Step05ActualNativeActualNoiseBondTracePrice432
import Step05ActualNativeOriginalCenterReadLocal432
import ActualOldNativeRawSuccessfulBondCompleteReadLocal432

/-! Actual six-factor compact noise bond value depends only on its
complete original successful pair/root/line roster, two frame slots
and the same coarse strike. Same Borel rooted minimizer and center
are used; fallback is not differentiated. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "X" => RawTopActualJointAllInput432 N M


theorem rawTopNativeActualNoiseBondReadLocal432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(p q:X)
    (hGood:rawSiteOK432 G (V p.1) e.1∧rawSiteOK432 G (V p.1) (advance e.1 e.2)∧rawBondOK432 G (V p.1) a e)
    (hRead:∀l∈actualOldNativeRawGoodBondReads432 G e,∀c:Fin 3,p.1 (l,c)=q.1 (l,c))
    (hFrame:∀y:Site M.val,y=e.1∨y=advance e.1 e.2→∀c:Fin 3,p.2.1 (y,c)=q.2.1 (y,c))
    (hStrike:∀c:Fin 3,p.2.2 (e,c)=q.2.2 (e,c)):
    rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e p=
      rawTopNativeActualNoiseBondFactors432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e q:=by
  have hU:∀l∈actualOldNativeRawGoodBondReads432 G e,V p.1 l=V q.1 l:=by
    intro l hl
    unfold actualOldPhysicalInsertedField432
    rw [show (fun c:Fin 3=>p.1 (l,c))=(fun c:Fin 3=>q.1 (l,c)) from funext (hRead l hl)]
  have hQ:=actualOldNativeRawSuccessfulBondCompleteReadLocal432 G (V p.1) (V q.1) a b hδQ e hGood hU
  have hC(y:Site M.val)(hy:y=e.1∨y=advance e.1 e.2):
      rawTopOriginalCenter432 G rad (V p.1) y=rawTopOriginalCenter432 G rad (V q.1) y:=by
    apply rawTopNativeOriginalCenterReadLocal432
    apply actualOldNativeRawRootedMinimumReadLocal432
    intro i j o l hl
    exact hU l (actualOldNativeRawGoodBondPairReads432 G e y hy i j o l hl)
  have hΦ(y:Site M.val)(hy:y=e.1∨y=advance e.1 e.2):
      actualFrameExpGroup (fun c=>p.2.1 (y,c))=actualFrameExpGroup (fun c=>q.2.1 (y,c)):=by
    rw [show (fun c:Fin 3=>p.2.1 (y,c))=(fun c:Fin 3=>q.2.1 (y,c)) from funext (hFrame y hy)]
  have hB:actualFrameExpGroup (fun c=>p.2.2 (e,c))=actualFrameExpGroup (fun c=>q.2.2 (e,c)):=by
    rw [show (fun c:Fin 3=>p.2.2 (e,c))=(fun c:Fin 3=>q.2.2 (e,c)) from funext hStrike]
  unfold rawTopNativeActualNoiseBondFactors432
  dsimp only
  rw [hQ,hC _ (Or.inl rfl),hC _ (Or.inr rfl),hΦ _ (Or.inl rfl),hΦ _ (Or.inr rfl),hB]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondReadLocal432
