import Step05ActualNativeKernelCurl432
import ActualOldNativeCenteredForestCoordinateCore432
import Step05ActualNativeClosedCochain432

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
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ


theorem rawTopNativeRawCoordEq432(x:Site N.val)(k:Fin 4):
    rawTopOrdinaryNativeCoord432 N x k=actualOldNativeCoord432 x k:=by
  unfold rawTopOrdinaryNativeCoord432 actualOldNativeCoord432
  have h : ∀ (n:ℕ)[NeZero n](f:Fin n),ZMod.finEquiv n f=(f.val:ZMod n):=by
    intro n hn f
    cases n with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ n=>rw [←ZMod.natCast_zmod_val (ZMod.finEquiv (n+1) f)];rfl
  exact h N.val (coord x k)

theorem rawTopNativeRawOfCoordInv432(x:RawTopOrdinaryCoordinate432 N)(j:Fin 4):
    actualOldNativeCoord432 (rawTopOrdinaryNativeOfCoord432 N x) j=x j:=by
  rw [←rawTopNativeRawCoordEq432]
  unfold rawTopOrdinaryNativeCoord432 rawTopOrdinaryNativeOfCoord432
  fin_cases j <;> simp [coord]

theorem rawTopNativeSignedSiteAdvance432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val)(j:Fin 4):
    rawTopOrdinarySignedNativeSite432 N cut center h (advance x j)=
      if h.2 j then advance (rawTopOrdinarySignedNativeSite432 N cut center h x) (h.1 j)
      else retreat (rawTopOrdinarySignedNativeSite432 N cut center h x) (h.1 j):=by
  apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
  intro k
  change actualOldNativeCoord432 _ k=actualOldNativeCoord432 _ k
  by_cases hs:h.2 j=true
  · rw [if_pos hs,actualOldNativeCoordAdvance432]
    unfold rawTopOrdinarySignedNativeSite432
    rw [rawTopNativeRawOfCoordInv432,rawTopNativeRawOfCoordInv432]
    unfold rawTopOrdinaryCutCoord432
    simp_rw [rawTopNativeRawCoordEq432,actualOldNativeCoordAdvance432]
    by_cases he:h.1 j=k
    · subst k
      simp [hs]
      ring
    · have hne:j≠h.1.symm k:=fun he'=>he (by simpa using congrArg h.1 he')
      simp [he,hne]
  · rw [if_neg hs,actualOldNativeCoordRetreat432]
    unfold rawTopOrdinarySignedNativeSite432
    rw [rawTopNativeRawOfCoordInv432,rawTopNativeRawOfCoordInv432]
    unfold rawTopOrdinaryCutCoord432
    simp_rw [rawTopNativeRawCoordEq432,actualOldNativeCoordAdvance432]
    by_cases he:h.1 j=k
    · subst k
      simp [hs]
      ring
    · have hne:j≠h.1.symm k:=fun he'=>he (by simpa using congrArg h.1 he')
      simp [he,hne]

theorem rawTopNativeSignedGradient432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(q:Site N.val→Fin 3→ℝ)(e:Link N.val)(c:Fin 3):
    rawTopOrdinarySignedPotential432 N cut center h (fun e c=>q e.1 c-q (advance e.1 e.2) c) e c=
      q (rawTopOrdinarySignedNativeSite432 N cut center h e.1) c-
      q (rawTopOrdinarySignedNativeSite432 N cut center h (advance e.1 e.2)) c:=by
  unfold rawTopOrdinarySignedPotential432
  rw [rawTopNativeSignedSiteAdvance432]
  by_cases hs:h.2 e.2=true
  · rw [if_pos hs,if_pos hs]
  · rw [if_neg hs,if_neg hs]
    dsimp only
    rw [advance_retreat]
    ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedGradient432
