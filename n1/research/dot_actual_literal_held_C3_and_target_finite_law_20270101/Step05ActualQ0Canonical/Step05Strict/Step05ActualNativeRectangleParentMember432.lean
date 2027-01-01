import Step05ActualNativeCompletedQ0Positive432
import ActualOldNativeCenteredForestCoordinateCore432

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

theorem rawTopNativeJointParentEq432(x:Site N.val):
    rawTopOriginalJointParent432 N M step x=XuGap.ActualReplicaPlaquette851.physicalParent step.L x:=by
  apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
  intro k
  have h1:=congrFun (actualA0OriginalNativeCoordSite432
    (actualA0OriginalNativeRegisteredParent432 (M:=M) step x)) k
  have h2:=XuGap.ActualReplicaPlaquette851.fromNativeSiteCoord
    (XuGap.ActualGeneratedSeedGeometry851.nativeCenteredParent (m:=M.val) step.L x) k
  change ((coord (rawTopOriginalJointParent432 N M step x) k).val:ZMod M.val)=_
  have hf:∀y:Site M.val,actualA0OriginalNativeSiteCoord432 y k=((coord y k).val:ZMod M.val):=by
    intro y
    unfold actualA0OriginalNativeSiteCoord432
    have h : ∀ (n:ℕ)[NeZero n](f:Fin n),ZMod.finEquiv n f=(f.val:ZMod n):=by
      intro n hn f
      cases n with
      | zero=>exact (NeZero.ne 0 rfl).elim
      | succ n=>
        rw [←ZMod.natCast_zmod_val (ZMod.finEquiv (n+1) f)]
        rfl
    exact h M.val (coord y k)
  rw [hf] at h1
  change ((coord (actualA0OriginalNativeSiteOfCoord432 (actualA0OriginalNativeRegisteredParent432 (M:=M) step x)) k).val:ZMod M.val)=_
  rw [h1]
  change _=((coord (XuGap.ActualReplicaPlaquette851.fromNativeSite (XuGap.ActualGeneratedSeedGeometry851.nativeCenteredParent step.L x)) k).val:ZMod M.val)
  rw [h2]
  rfl

theorem rawTopNativeRectangleParentMember432(P:ℕ)(hP:step.L≤P)(hN:2*P<N.val)
    (hBound:∀i:I,∀k:Fin 4,|T.lift i k|≤(P:ℤ))
    (hInj:Function.Injective T.lift)
    (hCover:∀z:LiftVector,(∀k:Fin 4,|z k|≤(P:ℤ))→∃i:I,T.lift i=z):
    ∀x:Site N.val,∃! i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x:=by
  intro x
  let z:=actualOldNativeCenteredOffset432 step.L x
  have hz:∀k:Fin 4,|z k|≤(P:ℤ):=by
    intro k
    have hmod:=Nat.mod_lt ((coord x k).val+(step.L-1)/2) step.hL
    have hc:(step.L-1)/2<step.L:=by have :=step.hL;omega
    unfold z actualOldNativeCenteredOffset432
    apply abs_le.mpr
    constructor <;> omega
  obtain ⟨i,hi⟩:=hCover z hz
  have hsite:(G).site (rawTopOriginalJointParent432 N M step x) i=x:=by
    change endSigned (fineCenter step.L step.hL hNM (rawTopOriginalJointParent432 N M step x)) (canonicalRoute (T.lift i))=x
    rw [hi,rawTopNativeJointParentEq432]
    apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
    intro k
    change actualOldNativeCoord432 (endSigned _ _) k=actualOldNativeCoord432 x k
    rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
    exact actualOldNativeRootOffset432 step.L step.hL hNM x k
  refine ⟨i,hsite,?_⟩
  intro j hj
  apply hInj
  funext k
  have he:=congrArg (fun y=>actualOldNativeCoord432 y k) (hj.trans hsite.symm)
  change actualOldNativeCoord432 (endSigned (fineCenter step.L step.hL hNM (rawTopOriginalJointParent432 N M step x))
    (canonicalRoute (T.lift j))) k=
      actualOldNativeCoord432 (endSigned (fineCenter step.L step.hL hNM (rawTopOriginalJointParent432 N M step x))
        (canonicalRoute (T.lift i))) k at he
  rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432,canonicalRoute_net,canonicalRoute_net] at he
  have heq:(T.lift j k:ZMod N.val)=(T.lift i k:ZMod N.val):=add_left_cancel he
  obtain ⟨d,hd⟩:((N.val:ℤ)∣T.lift i k-T.lift j k):=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
  have hAbs:|T.lift i k-T.lift j k|<(N.val:ℤ):=by
    have h1:=abs_le.mp (hBound i k)
    have h2:=abs_le.mp (hBound j k)
    have hN':2*(P:ℤ)<(N.val:ℤ):=by exact_mod_cast hN
    rw [abs_lt]
    constructor <;> linarith
  rw [hd,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤N.val)] at hAbs
  have hn:0<(N.val:ℤ):=by exact_mod_cast N.pos
  have h0:|d|<1:=by
    by_contra! h
    have hh:=mul_le_mul_of_nonneg_left h hn.le
    linarith
  have hd0:d=0:=by
    rw [abs_lt] at h0
    omega
  rw [hd0,mul_zero] at hd
  linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRectangleParentMember432
