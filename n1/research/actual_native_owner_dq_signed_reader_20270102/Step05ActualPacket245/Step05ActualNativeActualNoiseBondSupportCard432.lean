import Step05ActualNativeActualNoiseBondSupportReach432
import Step05ActualNativeFiniteWindowSum432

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


theorem rawTopNativeActualNoiseBondSupportCard432(P:ℕ)(hLift:∀i:I,∀j,|T.lift i j|≤(P:ℤ))
    (hL:step.L≤8*P)(e:Link M.val):
    let D:ℝ:=(2*(8*P/step.L)+3:ℕ)
    ((rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e).card:ℝ)≤
      Real.exp D * (3*(4*(step.L:ℝ)^4+5)*nativeShellConstant 1):=by
  classical
  intro D
  let R:=rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e
  let a:=rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L
  have hOne(q:S)(hq:q∈R):1≤Real.exp D*Real.exp (-1*dist (toNativeSite e.1) (a q)):=by
    rw [←Real.exp_add]
    apply Real.one_le_exp
    have h:=rawTopNativeActualNoiseBondSupportReach432 (hNM:=hNM) T axialDecode member decode δF δQ Cn P hLift hL e q hq
    unfold D a
    linarith
  calc
    (R.card:ℝ)=∑q∈R,(1:ℝ):=by simp
    _≤∑q∈R,Real.exp D*Real.exp (-1*dist (toNativeSite e.1) (a q)):=Finset.sum_le_sum hOne
    _≤∑q:S,Real.exp D*Real.exp (-1*dist (toNativeSite e.1) (a q)):=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>by positivity)
    _≤_:=by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rawTopNativeActualJointAllShell432 (hNM:=hNM) 1 (by norm_num) (toNativeSite e.1)) (Real.exp_nonneg _)

theorem rawTopNativeActualNoisePinnedBondCard432(P:ℕ)(hLift:∀i:I,∀j,|T.lift i j|≤(P:ℤ))
    (hL:step.L≤8*P)(q:S):
    let D:ℝ:=(2*(8*P/step.L)+3:ℕ)
    (((Finset.univ:Finset (Link M.val)).filter (fun e=>q∈
      rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e)).card:ℝ)≤
      Real.exp D*(12*nativeShellConstant 1):=by
  classical
  intro D
  let R:Finset (Link M.val):=Finset.univ.filter (fun e=>q∈
    rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e)
  let a:=rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L
  have hOne(e:Link M.val)(he:e∈R):1≤Real.exp D*Real.exp (-1*dist (a q) (toNativeSite e.1)):=by
    rw [←Real.exp_add]
    apply Real.one_le_exp
    have h:=rawTopNativeActualNoiseBondSupportReach432 (hNM:=hNM) T axialDecode member decode δF δQ Cn P hLift hL e q
      (Finset.mem_filter.mp he).2
    unfold D a
    rw [dist_comm]
    linarith
  have hCoarse:(∑e:Link M.val,Real.exp (-1*dist (a q) (toNativeSite e.1)))≤12*nativeShellConstant 1:=by
    let E:Link M.val↪(Link M.val×Fin 3):=⟨fun e=>(e,0),fun _ _ h=>congrArg Prod.fst h⟩
    have h:=rawTopNativeFiniteWindowSubsum432 E (fun e:Link M.val×Fin 3=>Real.exp (-1*dist (a q) (toNativeSite e.1.1)))
      (fun _=>Real.exp_nonneg _)
    exact h.trans (rawTopNativeActualCoarseStrikeShell432 (M:=M) 1 (by norm_num) (a q))
  calc
    (R.card:ℝ)=∑e∈R,(1:ℝ):=by simp
    _≤∑e∈R,Real.exp D*Real.exp (-1*dist (a q) (toNativeSite e.1)):=Finset.sum_le_sum hOne
    _≤∑e:Link M.val,Real.exp D*Real.exp (-1*dist (a q) (toNativeSite e.1)):=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>by positivity)
    _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left hCoarse (Real.exp_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondSupportCard432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoisePinnedBondCard432
