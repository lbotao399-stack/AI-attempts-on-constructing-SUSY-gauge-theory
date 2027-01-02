import Step05ActualNativeActualGaugeCellMember432
import Step05ActualNativeCanonicalX0FineColumnPeriod432
import Step05ActualNativeCrossPeriodTableMember432

/-! Actual selected original X0 at a fixed physical gauge cell and fine lifted coordinate, with true geometric parent/member and same actual finite draw index. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance gaugeCellColumnDecEq:DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualCenteredCellLabelCount851
theorem rawTopNativeX0ActualGaugeCellFineColumn432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (y0:LiftVector)(r:MidResidue step.L)(c:Fin 3)(q:RawTopNativeLiftedJetSlot432)
    (i:I)(hi:T.lift i=actualCenteredMidResidue step.L r)
    (hParent:∀x:Site N.val,∃!j:I,(G).site (rawTopOriginalJointParent432 N M step x) j=x)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d):
    let E:=rawTopNativeGaugeCellEquiv432 (hNM:=hNM)
    let x:=E.symm (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y0),r,c)
    let R:=fun j=>rawTopNativeCanonicalLiftFrameResponse432 N.val (fun t=>(step.L:ℤ)*y0 t) T.lift q j c
    rawTopOriginalX0432 N M G rad step x (.inl (rawTopNativePeriodizeLiftJet432 (n:=N.val) q))=
      -R i+(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*∑d:Fin step.J→(Fin 4→Fin step.L),R (T.member d):=by
  intro E x R
  have hy:=rawTopNativeGaugeCellParent432 (hNM:=hNM) y0 r c
  have hm:=rawTopNativeActualGaugeCellMember432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y0 r c i hi hParent
  have hs:=rawTopNativeActualCenterSampleMember432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hMember
  have hx:x=(x.1,c):=by rfl
  rw [hx]
  exact rawTopNativeX0ActualFineColumn432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen x.1 c q y0 hy i hm T.member (hs _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0ActualGaugeCellFineColumn432
