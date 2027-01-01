import Step05ActualNativeCopiedFineMarkRootedPrice432
import Step05ActualNativeTwoStageLocalPairModel432
import Step05ActualNativeNormalizedMeanCompactOrder432
import Step05ActualNativeMat2StarCLM432
import Step05ActualNativeActualSelectedDQSparseReceiver432
import Step05ActualNativeWeightedConnectorMeanJet432
import Step05ActualNativeActualRootedFromSameBorel432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import Step05ActualNativeBasedPhysicalUniformReentry432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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
open XuGap.ActualReplicaPlaquette851
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "Y"=>ActualFrameInput M.val×ℝ
local notation "Bank"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I

/-! Sparse original two-endpoint predictor connector all-K bound
using local ψL/R at true physical weak banks and retained actual words.
Uniform radius/caps from actual cardinal-uniform implicit branch;
full pair/preliminary/straight retained P populated by actual geometry.
No common global ψ or cardI/draw factor. -/
def rawTopNativeSparseLocalPairRadius432(K:ℕ):ℝ:=Classical.choose (rawTopNativeCopiedFineMarkRootedUniform432 K)
def rawTopNativeSparseLocalPairRootCap432(K:ℕ):ℝ:=Classical.choose (Classical.choose_spec (rawTopNativeCopiedFineMarkRootedUniform432 K))
def rawTopNativeSparseLocalPairWordCap432(K:ℕ):ℝ:=Classical.choose (rawTopNativeCopiedFineMarkMixedWordUniform432 K)
def rawTopNativeSparseLocalPairMeanCap432(K:ℕ):ℝ:=3*(rawTopNativeSparseLocalPairRootCap432 K+3*rawTopNativeSparseLocalPairWordCap432 K)

theorem rawTopNativeSparseLocalPairMeanUniform432(K:ℕ):
    let r:=rawTopNativeSparseLocalPairRadius432 K
    let C:=rawTopNativeSparseLocalPairMeanCap432 K
    0<r∧1≤C∧∀(V:Config M.val)(q:ActualOldDirectCol432 N)(e:Link M.val)(P:ℕ)
      (ψL ψR:Bank→Z),
      let U:=centeredReplica (n:=N.val) step.L V
      let b:=actualOldDirectFrameInput432 N q
      let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=M.val) step.L b
      let FL:=rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1)∘Q
      let FR:=rawTopNativeTwoStageActualBasedBank432 U (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2))∘Q
      (∀u v o,(rawTopNativeCopiedFineMarkDescriptors432 step.L q.1 (rawTopNativeBasedPairDescriptors432
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1)) u v o)).length≤P)→
      (∀u v o,(rawTopNativeCopiedFineMarkDescriptors432 step.L q.1 (rawTopNativeBasedPairDescriptors432
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2))) u v o)).length≤P)→
      (∀d:TagB,(rawTopNativeCopiedFineMarkDescriptors432 step.L q.1 (rawTopNativePathDescriptors432 (fineCenter step.L step.hL hNM e.1)
        (actualOrderedLiftRoute (T.order e.1) (T.lift ((G).sampleLeft e d))))).length≤P)→
      (∀d:TagB,(rawTopNativeCopiedFineMarkDescriptors432 step.L q.1 (rawTopNativePathDescriptors432 (fineCenter step.L step.hL hNM (advance e.1 e.2))
        (actualOrderedLiftRoute (T.order (advance e.1 e.2)) (T.lift ((G).sampleRight e d))))).length≤P)→
      (∀d:TagB,(rawTopNativeCopiedFineMarkDescriptors432 step.L q.1 (rawTopNativePathDescriptors432 ((G).site e.1 ((G).sampleLeft e d))
        (List.replicate (G).L (.inl e.2)))).length≤P)→
      ‖FL 0-actualOldBasedFlatBank432‖<r→‖FR 0-actualOldBasedFlatBank432‖<r→‖ψL (FL 0)‖<r→‖ψR (FR 0)‖<r→
      ContDiffAt ℝ K ψL (FL 0)→ContDiffAt ℝ K ψR (FR 0)→
      (∀ᶠ aa in 𝓝 (FL 0),actualOldBasedFrameY432 aa (ψL aa)=0)→
      (∀ᶠ aa in 𝓝 (FR 0),actualOldBasedFrameY432 aa (ψR aa)=0)→
      let F:=rawTopNativeTwoStageLocalPairMean432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e∘Q
      ContDiffAt ℝ K F 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k F 0‖≤(C*(1+P:ℝ))^k:=by
  intro r C
  let R:=rawTopNativeSparseLocalPairRootCap432 K
  let W:=rawTopNativeSparseLocalPairWordCap432 K
  obtain ⟨hr,hR,hRoot⟩:=Classical.choose_spec (Classical.choose_spec (rawTopNativeCopiedFineMarkRootedUniform432 K))
  obtain ⟨hW,hWord⟩:=Classical.choose_spec (rawTopNativeCopiedFineMarkMixedWordUniform432 K)
  have hR':1≤R:=hR
  have hW':1≤W:=hW
  have hC:1≤C:=by change 1≤3*(R+3*W);linarith
  refine ⟨hr,hC,?_⟩
  intro V q e P ψL ψR U b Q FL FR hBL hBR hPL hPR hLine hAL hAR hzL hzR hψL hψR heL heR F
  have hb:‖b‖≤1:=rawTopNativeActualDirectFineBasisNorm432 (N:=N) q
  have hmark:∀l:Link N.val,l≠q.1→∀c:Fin 3,b (l,c)=0:=rawTopNativeActualDirectFineBasisSupport432 (N:=N) q
  let D:ℝ:=(R+3*W)*(1+P:ℝ)
  have hD:1≤D:=by unfold D;nlinarith [show 0≤(P:ℝ) by positivity]
  let f:=fun p:Y=>fun d:TagB=>rawTopNativeTwoStageLocalPairConnector432 (hNM:=hNM) T axialDecode member decode δF δQ Cn ψL ψR U e d (Q p)
  have hConn(d:TagB):ContDiffAt ℝ K (fun p=>f p d) 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (fun p=>f p d) 0‖≤(3*D)^k:=by
    let Lf:=rawTopNativeWeakRootedModel432 ψL U (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1) T.r0 ((G).sampleLeft e d)∘Q
    let Rf:=rawTopNativeWeakRootedModel432 ψR U (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)) T.r0 ((G).sampleRight e d)∘Q
    let ds:=rawTopNativePathDescriptors432 ((G).site e.1 ((G).sampleLeft e d)) (List.replicate (G).L (.inl e.2))
    let Wf:=rawTopNativeTwoStageWordMatrix432 U ds∘Q
    let Af:=rawTopNativeMat2StarCLM432∘Rf
    have hLf:=hRoot I N.val M.val step.L V q.1 b hb hmark (fineCenter step.L step.hL hNM e.1) T.lift (T.order e.1) T.r0 ((G).sampleLeft e d) P hBL (hPL d) ψL hAL hzL hψL heL
    have hRf:=hRoot I N.val M.val step.L V q.1 b hb hmark (fineCenter step.L step.hL hNM (advance e.1 e.2)) T.lift (T.order (advance e.1 e.2)) T.r0 ((G).sampleRight e d) P hBR (hPR d) ψR hAR hzR hψR heR
    have hWf:ContDiffAt ℝ K Wf 0:=((rawTopNativeTwoStageWordSmooth432 U ds).comp Q.contDiff).contDiffAt.of_le (by simp)
    have hAf:ContDiffAt ℝ K Af 0:=rawTopNativeMat2StarCLM432.contDiff.contDiffAt.comp 0 hRf.1
    have hRD:R*(1+P:ℝ)≤D:=by unfold D;gcongr;linarith
    have hWj(k:ℕ)(hk:k≤K):‖iteratedFDeriv ℝ k Wf 0‖≤D^k:=by
      refine (hWord N.val M.val step.L V q.1 b hb hmark ds 0 (by simp) k hk).trans ?_
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hlen:((3*(rawTopNativeCopiedFineMarkDescriptors432 step.L q.1 ds).length:ℕ):ℝ)≤3*(P:ℝ):=by exact_mod_cast (Nat.mul_le_mul_left 3 (hLine d))
      have hW0:0≤W:=by linarith
      refine (mul_le_mul_of_nonneg_right hlen hW0).trans ?_
      change 3*(P:ℝ)*W≤D
      unfold D
      nlinarith [show 0≤(P:ℝ) by positivity,mul_nonneg (show 0≤R by linarith) (show 0≤(P:ℝ) by positivity)]
    have hAj(k:ℕ)(hk:k≤K):‖iteratedFDeriv ℝ k Af 0‖≤D^k:=by
      refine (rawTopNativeMat2StarCLM432.norm_iteratedFDeriv_comp_left hRf.1 (x:=0) (n:=k) (by exact_mod_cast hk)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) rawTopNativeMat2StarNorm432).trans ((hRf.2 k hk).trans (pow_le_pow_left₀ (by positivity) hRD _))
    let fs:List (Y→Mat2):=[Lf,Wf,Af]
    have hfs:∀g∈fs,ContDiffAt ℝ K g 0:=by
      intro g hg
      simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl
      · exact hLf.1
      · exact hWf
      · exact hAf
    have hJ:∀g∈fs,∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k g 0‖≤D^k:=by
      intro g hg k hk
      simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl
      · exact (hLf.2 k hk).trans (pow_le_pow_left₀ (by positivity) hRD _)
      · exact hWj k hk
      · exact hAj k hk
    have hEq:(fun p=>f p d)=rawTopNativeOrderedFunctionProduct432 fs:=by
      funext p
      have hl:rawTopNativeTwoStageModelRooted432 (hNM:=hNM) T ψL U e.1 ((G).sampleLeft e d) (Q p)=Lf p:=rfl
      have hr:rawTopNativeTwoStageModelRooted432 (hNM:=hNM) T ψR U (advance e.1 e.2) ((G).sampleRight e d) (Q p)=Rf p:=rfl
      have hw:rawTopNativeTwoStageWordMatrix432 U ds (Q p)=Wf p:=rfl
      have ha:star (Rf p)=Af p:=rfl
      unfold f rawTopNativeTwoStageLocalPairConnector432
      dsimp only
      rw [hl,hr]
      change Lf p * rawTopNativeTwoStageWordMatrix432 U ds (Q p) * star (Rf p)=_
      rw [hw,ha]
      simp [rawTopNativeOrderedFunctionProduct432,fs,mul_assoc]
    rw [hEq]
    refine ⟨rawTopNativeOrderedFunctionProductContDiffAtOrder432 K fs 0 hfs,?_⟩
    intro k hk
    simpa only [fs,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.cast_ofNat] using rawTopNativeOrderedLocalProductDerivativePriceOrder432 K fs 0 D (by linarith) hfs hJ k hk
  have he:F=(fun p:Y=>∑d:TagB,rawBondWeight432 G e d • f p d):=by
    funext p;unfold F rawTopNativeTwoStageLocalPairMean432 f;simp
  rw [he]
  refine ⟨?_,?_⟩
  · apply ContDiffAt.sum;intro d _
    change ContDiffAt ℝ K ((fun _ :Y=>rawBondWeight432 G e d) • (fun p=>f p d)) 0
    exact contDiffAt_const.smul (hConn d).1
  · intro k hk
    have h:=rawTopNativeWeightedMeanJet432 (rawBondWeight432 G e) (rawBondWeightNonneg432 G e) (rawBondWeightUnit432 G e) f 0 k _ (by positivity)
      (fun d=>(hConn d).1.of_le (by exact_mod_cast hk)) (fun d=>(hConn d).2 k hk)
    have hCD:3*D=C*(1+P:ℝ):=by change 3*((R+3*W)*(1+P:ℝ))=3*(R+3*W)*(1+P:ℝ);ring
    rwa [hCD] at h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSparseLocalPairMeanUniform432
