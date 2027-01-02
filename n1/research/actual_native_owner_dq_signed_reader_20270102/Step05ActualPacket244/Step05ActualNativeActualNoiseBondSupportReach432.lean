import Step05ActualNativeActualNoiseBondSupport432
import Step05ActualNativeJointAllCellShell432
import ActualOldNativeRawBondReadsFromPhysicalCenter432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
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



local notation "S"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq S:=Classical.decEq _

local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem rawTopNativeActualNoiseBondSupportReach432(P:ℕ)(hLift:∀i:I,∀j,|T.lift i j|≤(P:ℤ))
    (hL:step.L≤8*P)(e:Link M.val)(q:S)
    (hmem:q∈rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e):
    dist (toNativeSite e.1) (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L q)≤
      (2*(8*P/step.L)+3:ℕ):=by
  let K:=8*P
  let D:=2*(K/step.L)+3
  have hOne(i:I)(o:FrameOrder):(actualOrderedLiftRoute o (T.lift i)).length≤K:=by
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,P:=Finset.sum_le_sum (fun k _=>by
        have hh:=hLift i k
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _≤K:=by unfold K;simp;omega
  have hPath(i j:I)(o:FrameOrder):(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K:=by
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
        have hi:=abs_le.mp (hLift i k)
        have hj:=abs_le.mp (hLift j k)
        have hh:|(T.lift j-T.lift i) k|≤(2:ℤ)*P:=by
          change |T.lift j k-T.lift i k|≤_
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=K:=by unfold K;simp;ring
  have hCanonical(i:I):(canonicalRoute (T.lift i)).length≤K:=by
    let o:FrameOrder:=Classical.choice inferInstance
    rw [←actualOldOrderedLiftRouteLenEq432 o (T.lift i)]
    exact hOne i o
  rcases q with q|q
  · have hq: q.1∈actualOldNativeRawGoodBondReads432 G e:=
      (rawTopNativeNoiseBondSupportFine432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e q.1 q.2).mp hmem
    have hh:=actualOldNativeRawBondReadsFromPhysicalCenter432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      e.1 e 0 D K (by rw [nativeSupSelf])
      (by unfold D;omega) hL hCanonical hPath hOne q.1 hq
    unfold actualOldFineParentWeakSet432 at hh
    have hD: XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite e.1) (nativeCenteredParent (m:=M.val) step.L q.1.1)≤D:=(Finset.mem_filter.mp hh).2
    change ((XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite e.1)
      (nativeCenteredParent (m:=M.val) step.L q.1.1):ℕ):ℝ)≤(D:ℝ)
    exact_mod_cast hD
  · rcases q with q|q
    · have hq:q.1=e.1∨q.1=advance e.1 e.2:=
        (rawTopNativeNoiseBondSupportFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e q.1 q.2).mp hmem
      rcases hq with hq|hq
      · change dist (toNativeSite e.1) (toNativeSite q.1)≤_
        rw [hq,dist_self];positivity
      · have hh:=actualOldNativeWeakEndpointRadius432 e.1 [.inl e.2]
        have he:XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite e.1) (toNativeSite (advance e.1 e.2))≤1:=by
          simpa [endSigned,stepEnd] using hh
        change dist (toNativeSite e.1) (toNativeSite q.1)≤_
        rw [hq]
        change ((XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite e.1)
          (toNativeSite (advance e.1 e.2)):ℕ):ℝ)≤(D:ℝ)
        have hD:1≤D:=by unfold D;omega
        exact_mod_cast he.trans hD
    · have hq:q.1=e:=(rawTopNativeNoiseBondSupportStrike432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e q.1 q.2).mp hmem
      change dist (toNativeSite e.1) (toNativeSite q.1.1)≤_
      rw [hq,dist_self]
      positivity
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondSupportReach432
