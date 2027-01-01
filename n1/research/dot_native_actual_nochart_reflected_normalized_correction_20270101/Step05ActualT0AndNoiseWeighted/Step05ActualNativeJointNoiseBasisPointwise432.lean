import Step05ActualNativeJointBondActualLine432
import Step05ActualNativeX0WeightedSupport432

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
local instance jointNoiseBasisMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeJointNoiseBasisPointwise432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (S:ℕ)(hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (η:ℝ)(hη:0≤η)(e:Link M.val)(c:Fin 3)(j:RawTopOriginalJointTangent432 N M):
    let D:=dist (toNativeSite e.1) (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L j)
    Real.exp (η*D)*|rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c (Pi.single j 1)|≤
      Real.exp (η*(S+step.L:ℝ))*(step.L+2:ℝ):=by
  classical
  intro D
  let p:Y:=Pi.single j 1
  let z:=toNativeSite e.1
  let A0:=fun l:Link N.val=>p (.inl (l,c))
  let a0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
  let C:ℝ:=Fintype.card (Fin step.J→(Fin 4→Fin step.L))
  let f:=fun d:Fin step.J→(Fin 4→Fin step.L)=>sumSigned A0 ((G).site e.1 (T.member d)) (List.replicate step.L (.inl e.2))
  have hC:0<C:=by unfold C;positivity
  have hp(i:RawTopOriginalJointTangent432 N M):|p i|≤1:=by
    by_cases h:i=j <;> simp [p,Pi.single_apply,h]
  have hF(d:Fin step.J→(Fin 4→Fin step.L)):|f d|≤(step.L:ℝ):=by
    unfold f
    simpa only [List.length_replicate,mul_one] using rawTopNativeSignedPathAbs432 A0 1 (by norm_num) (fun l=>hp (.inl (l,c))) ((G).site e.1 (T.member d)) (List.replicate step.L (.inl e.2))
  have hf:|C⁻¹*∑d:Fin step.J→(Fin 4→Fin step.L),f d|≤step.L:=by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hC.le)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun d _=>hF d))) (inv_nonneg.mpr hC.le)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change C⁻¹*(C*(step.L:ℝ))=_
    rw [←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
  have hb:=rawTopNativeJointBondActualLine432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember p e c
  change rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p=
    p (.inr (e.1,c))-p (.inr (advance e.1 e.2,c))+C⁻¹*∑d:Fin step.J→(Fin 4→Fin step.L),f d at hb
  have hAbs:|rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p|≤(step.L+2:ℝ):=by
    rw [hb]
    rw [sub_eq_add_neg]
    have hh:= (abs_add_le (p (.inr (e.1,c))) (-p (.inr (advance e.1 e.2,c))))
    rw [abs_neg] at hh
    refine ((abs_add_le _ _).trans (add_le_add (hh.trans (add_le_add (hp _) (hp _))) hf)).trans_eq (by ring)
  by_cases hD:D≤S+step.L
  · change Real.exp (η*D)*|rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p|≤_
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD hη)) hAbs (abs_nonneg _) (Real.exp_nonneg _)
  · have hfar:(S+step.L:ℝ)<D:=lt_of_not_ge hD
    have hSiteBall(i:I):dist z (nativeCenteredParent (m:=M.val) step.L ((G).site e.1 i))≤S:=by
      have hroot:toNativeSite e.1=nativeCenteredParent (m:=M.val) step.L (fineCenter step.L step.hL hNM e.1):=by
        rw [←actualOldNativePhysicalParentToNative432,fineCenterParent]
      unfold z
      rw [hroot]
      change dist (nativeCenteredParent (m:=M.val) step.L (fineCenter step.L step.hL hNM e.1))
        (nativeCenteredParent (m:=M.val) step.L (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute (T.lift i))))≤_
      exact (actualOldNativeParentPathDist432 step.L hNM _ _).trans (by exact_mod_cast hSite i)
    have hVan(l:Link N.val)(hl:dist z (nativeCenteredParent (m:=M.val) step.L l.1)≤S+step.L):
        A0 l=0:=by
      have hne:(Sum.inl (l,c):RawTopOriginalJointTangent432 N M)≠j:=by
        intro hh
        have hh':a0 (.inl (l,c))=a0 j:=congrArg a0 hh
        change nativeCenteredParent (m:=M.val) step.L l.1=a0 j at hh'
        rw [hh'] at hl
        exact (not_lt_of_ge hl) hfar
      simp [A0,p,Pi.single_apply,hne]
    have hZero(d:Fin step.J→(Fin 4→Fin step.L)):f d=0:=by
      unfold f
      exact rawTopNativeSignedPathSupport432 step.L hNM z (S+step.L:ℝ) A0 hVan _ _
        (by simp only [List.length_replicate];linarith [hSiteBall (T.member d)])
    have hstep1:(1:ℝ)≤step.L:=by exact_mod_cast step.hL
    have hframe(y:Site M.val)(hy:dist z (toNativeSite y)≤1):p (.inr (y,c))=0:=by
      have hne:(Sum.inr (y,c):RawTopOriginalJointTangent432 N M)≠j:=by
        intro hh
        have hh':a0 (.inr (y,c))=a0 j:=congrArg a0 hh
        change toNativeSite y=a0 j at hh'
        rw [hh'] at hy
        change D≤1 at hy
        linarith
      simp [p,Pi.single_apply,hne]
    have hleft:p (.inr (e.1,c))=0:=hframe e.1 (by unfold z;rw [dist_self];norm_num)
    have hright:p (.inr (advance e.1 e.2,c))=0:=hframe _ (by
      -- Coarse positive advance is a unit move in the literal native metric.
      have he:=actualOldNativeParentAdvanceDist432 (m:=M.val) 1 (by simp) e.1 e.2
      have hp(x:Site M.val):nativeCenteredParent (m:=M.val) 1 x=toNativeSite x:=by
        funext j
        change ((((coord x j).val+(1-1)/2)/1:ℕ):ZMod M.val)=((coord x j).val:ZMod M.val)
        simp
      rw [hp,hp] at he
      exact he)
    change Real.exp (η*D)*|rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p|≤_
    rw [hb,hleft,hright]
    simp_rw [hZero]
    simp
    positivity
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointNoiseBasisPointwise432
