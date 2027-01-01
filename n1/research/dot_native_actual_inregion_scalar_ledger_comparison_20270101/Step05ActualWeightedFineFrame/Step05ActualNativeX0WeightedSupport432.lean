import Step05ActualNativeX0FlatResponse432
import Step05ActualNativeSignedPathSupport432
import Step05ActualNativeJointAnchor432
import Step05ActualNativeRectangleParentMember432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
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
local instance x0SupportMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeX0WeightedSupport432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)(S:ℕ)
    (hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (q:RawTopOriginalGaugeSite432 N)(j:RawTopOriginalJointTangent432 N M)
    (hFar:((S+K:ℕ):ℝ)<dist (rawTopNativeFineGaugeAnchor432 N M step.L q) (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L j)):
    rawTopOriginalX0432 N M G rad step q j=0:=by
  classical
  let y:=rawTopOriginalJointParent432 N M step q.1
  let i:=rawTopOriginalJointMember432 N M G step q.1
  let p:Y:=Pi.single j 1
  let A0:=fun e:Link N.val×Fin 3=>p (.inl e)
  let z:=rawTopNativeFineGaugeAnchor432 N M step.L q
  let a:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
  have hz:z=toNativeSite y:=by
    unfold z y rawTopNativeFineGaugeAnchor432
    rw [rawTopNativeJointParentEq432]
    exact (actualOldNativePhysicalParentToNative432 step.L q.1).symm
  have hSiteBall(i':I):dist z (nativeCenteredParent (m:=M.val) step.L ((G).site y i'))≤S:=by
    have hroot:toNativeSite y=nativeCenteredParent (m:=M.val) step.L (fineCenter step.L step.hL hNM y):=by
      rw [←actualOldNativePhysicalParentToNative432,fineCenterParent]
    rw [hz,hroot]
    change dist (nativeCenteredParent (m:=M.val) step.L (fineCenter step.L step.hL hNM y))
      (nativeCenteredParent (m:=M.val) step.L (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i'))))≤_
    exact (actualOldNativeParentPathDist432 step.L hNM _ _).trans (by exact_mod_cast hSite i')
  have hVan(e:Link N.val)(he:dist z (nativeCenteredParent (m:=M.val) step.L e.1)≤S+K):
      A0 (e,q.2)=0:=by
    have hne:(Sum.inl (e,q.2):RawTopOriginalJointTangent432 N M)≠j:=by
      intro hh
      have hh':a (.inl (e,q.2))=a j:=congrArg a hh
      change nativeCenteredParent (m:=M.val) step.L e.1=a j at hh'
      rw [hh'] at he
      exact (not_lt_of_ge he) (by simpa using hFar)
    simp [A0,p,Pi.single_apply,hne]
  have hFrame:p (.inr (y,q.2))=0:=by
    have hne:(Sum.inr (y,q.2):RawTopOriginalJointTangent432 N M)≠j:=by
      intro hh
      have hh':a (.inr (y,q.2))=a j:=congrArg a hh
      change toNativeSite y=a j at hh'
      change ((S+K:ℕ):ℝ)<dist z (a j) at hFar
      rw [hz,←hh',dist_self] at hFar
      have h0:0≤((S+K:ℕ):ℝ):=by positivity
      linarith
    simp [p,Pi.single_apply,hne]
  have hR(i':I):rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 y i' q.2=0:=by
    unfold rawTopNativeFlatFrameResponse432 frameResponse
    have hzero(j':I)(o:FrameOrder):sumSigned (fun e=>A0 (e,q.2)) ((G).site y i') ((G).pairPath y i' j' o)=0:=
      rawTopNativeSignedPathSupport432 step.L hNM z (S+K:ℝ) _ hVan _ _
        (by have h:(((G).pairPath y i' j' o).length:ℝ)≤K:=by exact_mod_cast hLen y i' j' o
            linarith [hSiteBall i'])
    simp_rw [hzero,mul_zero,Finset.sum_const_zero]
    simp
  have hX:=rawTopNativeX0FlatResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen p q
  change (rawTopOriginalX0432 N M G rad step*ᵥp) q=
    -p (.inr (y,q.2))-rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn A0 y i q.2+
      ((Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*
        (∑d:Fin step.J→(Fin 4→Fin step.L),rawTopNativeFlatFrameResponse432 (hNM:=hNM)
          T axialDecode member decode δF δQ Cn A0 y (rawTopOriginalCenterSample432 G y d) q.2)) at hX
  simp_rw [hFrame,hR] at hX
  have he:(rawTopOriginalX0432 N M G rad step*ᵥp) q=rawTopOriginalX0432 N M G rad step q j:=by
    simp [Matrix.mulVec,dotProduct,p,Pi.single_apply]
  rw [he] at hX
  simpa using hX

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0WeightedSupport432
