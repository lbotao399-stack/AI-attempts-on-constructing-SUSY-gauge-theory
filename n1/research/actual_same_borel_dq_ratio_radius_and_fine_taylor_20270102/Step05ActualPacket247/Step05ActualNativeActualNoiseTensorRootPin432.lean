import Step05ActualNativeActualNoiseBondSupportCard432
import Step05ActualNativeTensorPinnedSubstitution432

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
local notation "Input" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "X" => RawTopActualJointAllInput432 N M



local notation "S"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq S:=Classical.decEq _

local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val



theorem rawTopNativeActualNoiseTensorRootPin432(rad:ℝ)(a0:Site M.val→TagA)(b0:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (P:ℕ)(hLift:∀i:I,∀j,|T.lift i j|≤(P:ℤ))(hL:step.L≤8*P)
    (k:ℕ)(ρ B:ℝ)(hρ:0≤ρ)(hB:0≤B)
    (hs:∀e:Link M.val,ContDiffAt ℝ k (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a0 b0 hδQ e) 0)
    (hPoint:∀e:Link M.val,∀v:Fin k→S,|rawTopNativeJointAllDerivativeTensor432 N M
      (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a0 b0 hδQ e) k v|≤B):
    let D:ℝ:=(2*(8*P/step.L)+3:ℕ)
    let A:=Real.exp D*(3*(4*(step.L:ℝ)^4+5)*nativeShellConstant 1)
    let H:=Real.exp D*(12*nativeShellConstant 1)
    let T0:=fun e:Link M.val=>rawTopNativeJointAllDerivativeTensor432 N M
      (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a0 b0 hδQ e) k
    let w:=fun e:Link M.val=>fun v:Fin k→S=>rawTopNativeTensorRootWeight432
      (fun e:Link M.val=>toNativeSite e.1) (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L) ρ T0 e v
    (∀e:Link M.val,∑v:Fin k→S,w e v≤A^k*B*Real.exp (ρ*(k:ℝ)*D))∧
    (∀j:Fin k,∀q:S,(∑e:Link M.val,∑v:Fin k→S,if v j=q then w e v else 0)≤
      H*(A^k*B*Real.exp (ρ*(k:ℝ)*D))):=by
  classical
  intro D A H T0 w
  have hShell:0≤nativeShellConstant 1:=tsum_nonneg fun _=>by positivity
  let R:=fun e:Link M.val=>rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e
  have hzero(e:Link M.val)(v:Fin k→S)(hv:¬∀j,v j∈R e):w e v=0:=by
    obtain ⟨j,hj⟩:=not_forall.mp hv
    have hz:=rawTopNativeActualNoiseBondTensorAbsent432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      rad a0 b0 hδQ e k v j
      (rawTopNativeActualNoiseBondGoodGerm432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a0 b0 hδQ e hδ hsmall hQpos)
      (hs e) hj
    unfold w rawTopNativeTensorRootWeight432 T0
    rw [hz,abs_zero,zero_mul]
  have hW(e:Link M.val)(v:Fin k→S):0≤w e v:=by unfold w rawTopNativeTensorRootWeight432;positivity
  have hroot(e:Link M.val):∑v:Fin k→S,w e v≤A^k*B*Real.exp (ρ*(k:ℝ)*D):=by
    let good:Finset (Fin k→S):=Finset.univ.filter (fun v=>∀j,v j∈R e)
    have hGood(v:Fin k→S):v∈good↔∀j,v j∈R e:=by simp [good]
    have hcard:good.card≤(R e).card^k:=by
      let E:↥good→(Fin k→↥(R e)):=fun v j=>⟨v.val j,(hGood _).mp v.property j⟩
      have hInj:Function.Injective E:=by
        intro v u h
        apply Subtype.ext
        funext j
        exact congrArg Subtype.val (congrFun h j)
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective E hInj
    have hA:((R e).card:ℝ)≤A:=rawTopNativeActualNoiseBondSupportCard432 (hNM:=hNM) T axialDecode member decode δF δQ Cn P hLift hL e
    have hBnd(v:Fin k→S)(hv:v∈good):w e v≤B*Real.exp (ρ*(k:ℝ)*D):=by
      have hD(t:Fin k):dist (toNativeSite e.1) (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L (v t))≤D:=
        rawTopNativeActualNoiseBondSupportReach432 (hNM:=hNM) T axialDecode member decode δF δQ Cn P hLift hL e (v t) ((hGood _).mp hv t)
      have hExp:(∏t:Fin k,Real.exp (ρ*dist (toNativeSite e.1)
          (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) step.L (v t))))≤Real.exp (ρ*(k:ℝ)*D):=by
        calc
          _≤∏_:Fin k,Real.exp (ρ*D):=Finset.prod_le_prod (fun _ _=>Real.exp_nonneg _) (fun t _=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD t) hρ))
          _=_:=by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_nat_mul];congr 1;ring
      unfold w rawTopNativeTensorRootWeight432
      exact mul_le_mul (hPoint e v) hExp (Finset.prod_nonneg (fun _ _=>Real.exp_nonneg _)) hB
    calc
      _=∑v∈good,w e v:=by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        exact hzero e v (fun h=>hv ((hGood _).mpr h))
      _≤∑v∈good,B*Real.exp (ρ*(k:ℝ)*D):=Finset.sum_le_sum hBnd
      _≤_:=by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hC:(good.card:ℝ)≤((R e).card:ℝ)^k:=by exact_mod_cast hcard
        exact (mul_le_mul_of_nonneg_right (hC.trans (pow_le_pow_left₀ (by positivity) hA k))
          (mul_nonneg hB (Real.exp_nonneg _))).trans_eq (by ring)
  refine ⟨hroot,?_⟩
  intro j q
  let E:Finset (Link M.val):=Finset.univ.filter (fun e=>q∈R e)
  let C:=A^k*B*Real.exp (ρ*(k:ℝ)*D)
  have hC:0≤C:=by unfold C A;positivity
  have hp(e:Link M.val):(∑v:Fin k→S,if v j=q then w e v else 0)≤(if e∈E then C else 0):=by
    by_cases he:e∈E
    · rw [if_pos he]
      exact (Finset.sum_le_sum (fun v _=>by split <;> simp_all [hW e v])).trans (hroot e)
    · rw [if_neg he]
      have hn:q∉R e:=fun h=>he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hz(v:Fin k→S):(if v j=q then w e v else 0)=0:=by
        by_cases hv:v j=q
        · rw [if_pos hv]
          exact hzero e v (fun h=>hn (hv▸h j))
        · simp [hv]
      simp_rw [hz]
      simp
  calc
    _≤∑e:Link M.val,if e∈E then C else 0:=Finset.sum_le_sum (fun e _=>hp e)
    _=(E.card:ℝ)*C:=by rw [←Finset.sum_filter];simp
    _≤_:=mul_le_mul_of_nonneg_right (rawTopNativeActualNoisePinnedBondCard432 (hNM:=hNM) T axialDecode member decode δF δQ Cn P hLift hL q) hC
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseTensorRootPin432
