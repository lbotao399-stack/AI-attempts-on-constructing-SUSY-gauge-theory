import Step05ActualNativeStationaryL0Price432
import Step05ActualNativeRtotEnergy432
import Step05ActualNativeX0RtotGaugeIdentity432
import Step05ReboundOriginalL0Core432
import Step05ActualNativeColorQuaternionRead432
import Step05ActualNativeRawCenterFlatAllSitesCondition432
import Step05ReboundOriginalRtotCore432
import Step05ActualNativePureGaugeInput432
import Step05ActualNativeRawJointNoiseHomogeneous432
import Step05ReboundOriginalX0Core432
import Step05ActualNativeRawCenterFlatAllSites432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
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


theorem rawTopNativePfineEnergy432(p:Y):
    rawTopNativeSqEnergy432 (rawTopOriginalPfine432 N M*ᵥp)≤rawTopNativeSqEnergy432 p:=by
  classical
  have hp:∀e,(rawTopOriginalPfine432 N M*ᵥp) e=p (.inl e):=by
    intro e
    unfold rawTopOriginalPfine432 Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single (.inl e)]
    · simp
    · intro j _ hj;simp [hj]
    · simp
  unfold rawTopNativeSqEnergy432
  simp_rw [hp]
  rw [Fintype.sum_sum_type]
  have h:0≤∑x,(p (.inr x))^2:=by positivity
  linarith

theorem rawTopNativeRfineEnergy432(q:RawTopOriginalGaugeSite432 N→ℝ):
    rawTopNativeSqEnergy432 (rawTopOriginalRfine432 N*ᵥq)≤17*rawTopNativeSqEnergy432 q:=by
  classical
  unfold rawTopNativeSqEnergy432
  simp_rw [rawTopNativeRfineAction432]
  let e:=fun j:Fin 4=>Equiv.prodCongr (rawTopNativeAdvanceEquiv432 (m:=N.val) j) (Equiv.refl (Fin 3))
  have hh:=rawTopNativeGaugeShiftEnergy432 e q
  have he:(∑p:Link N.val×Fin 3,(q (p.1.1,p.2)-q (advance p.1.1 p.1.2,p.2))^2)=
      ∑j:Fin 4,∑x:RawTopOriginalGaugeSite432 N,(q x-q (e j x))^2:=by
    let f:(Link N.val×Fin 3)≃(Fin 4×RawTopOriginalGaugeSite432 N) := {
      toFun := fun x=>(x.1.2,(x.1.1,x.2))
      invFun := fun y=>((y.2.1,y.1),y.2.2)
      left_inv x:=by rcases x with ⟨⟨x,j⟩,c⟩;rfl
      right_inv y:=by rcases y with ⟨j,⟨x,c⟩⟩;rfl }
    calc
      _=∑u:Fin 4×RawTopOriginalGaugeSite432 N,(q u.2-q (e u.1 u.2))^2:=Fintype.sum_equiv f _ _ (fun _=>rfl)
      _=_:=Fintype.sum_prod_type _
  rw [he]
  norm_num at hh
  exact hh.trans (by gcongr <;> norm_num)

theorem rawTopNativeL0FromX0Energy432(rad:ℝ)(B:ℝ)(hB:0≤B)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hX:∀p:Y,rawTopNativeSqEnergy432 (rawTopOriginalX0432 N M G rad step*ᵥp)≤B*rawTopNativeSqEnergy432 p):
    ∀p:Y,rawTopNativeSqEnergy432 (rawTopOriginalL0432 N M G rad step*ᵥp)≤(544+2*B)*rawTopNativeSqEnergy432 p:=by
  intro p
  let S:=rawTopOriginalT0432 N step
  let R:=rawTopOriginalRfine432 N
  let P:=rawTopOriginalPfine432 N M
  let X:=rawTopOriginalX0432 N M G rad step
  let α:=((step.L:ℝ)⁻¹)^2
  have ht:∀v,rawTopNativeSqEnergy432 (S*ᵥv)≤rawTopNativeSqEnergy432 v:=rawTopNativeT0Contraction432 step
  have hr:∀q,rawTopNativeSqEnergy432 (R*ᵥq)≤17*rawTopNativeSqEnergy432 q:=fun q=>rawTopNativeRfineEnergy432 q
  have hrt:=rawTopNativeMatrixTransposeEnergy432 R 17 (by norm_num) hr (P*ᵥp)
  have hP:=rawTopNativePfineEnergy432 p
  have hpoly:=rawTopNativeMatrixFourPolyEnergy432 S ht (Rᵀ*ᵥ(P*ᵥp))
  have hpow:=rawTopNativeMatrixPowEnergy432 S ht (X*ᵥp) 3
  have hα:0≤α∧α≤1:=by
    have hL:1≤(step.L:ℝ):=by exact_mod_cast step.hL
    unfold α
    constructor
    · positivity
    · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  have hscale:rawTopNativeSqEnergy432 (α • (S^3*ᵥ(X*ᵥp)))≤rawTopNativeSqEnergy432 (S^3*ᵥ(X*ᵥp)):=by
    unfold rawTopNativeSqEnergy432
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,mul_pow]
    have hα2:α^2≤1:=pow_le_one₀ hα.1 hα.2
    nlinarith [mul_le_mul_of_nonneg_right hα2 (sq_nonneg ((S^3*ᵥ(X*ᵥp)) i))]
  unfold rawTopOriginalL0432
  rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  change rawTopNativeSqEnergy432 ((1+S+S^2+S^3)*ᵥ(Rᵀ*ᵥ(P*ᵥp))+α • (S^3*ᵥ(X*ᵥp)))≤_
  have hh:=rawTopNativeSqEnergyAdd432 ((1+S+S^2+S^3)*ᵥ(Rᵀ*ᵥ(P*ᵥp))) (α • (S^3*ᵥ(X*ᵥp)))
  linarith only [hh,hscale,hP,hrt,hpoly,hpow,hX p]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeL0FromX0Energy432
