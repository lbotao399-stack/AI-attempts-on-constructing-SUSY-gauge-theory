import Step05ActualNativeCopiedFineMarkReadCount432
import Step05ActualNativeTwoStageInsertedWord432

/-! Actual centered replica coarse external insertion plus independent
single fine inner mark, with EXACT filtered ordered word. The combined
input pullback contracts in max norm. External crossing read count
and true marked fine occurrence count (≤3 for original based pair)
therefore give an all-order price before L/N, not full path length.
No mark on an interior copied identity edge is dropped. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "A"=>ActualFrameInput n
local notation "C"=>ActualFrameInput m

def rawTopNativeCopiedExternalInput432(L:ℕ):C→L[ℝ]A:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun a q=>if crosses L q.1.1 q.1.2 then a ((physicalParent (m:=m) L q.1.1,q.1.2),q.2) else 0
    map_add':=by intro a b;funext q;by_cases h:crosses L q.1.1 q.1.2 <;>simp [h]
    map_smul':=by intro t a;funext q;by_cases h:crosses L q.1.1 q.1.2 <;>simp [h] }

theorem rawTopNativeCopiedExternalInputNorm432(L:ℕ):‖rawTopNativeCopiedExternalInput432 (n:=n) (m:=m) L‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro q
  change ‖if crosses L q.1.1 q.1.2 then a ((physicalParent (m:=m) L q.1.1,q.1.2),q.2) else 0‖≤‖a‖
  split
  · exact norm_le_pi_norm a _
  · simp

theorem rawTopNativeCopiedExternalInsertion432(L:ℕ)(V:Config m)(a:C):
    actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V) (rawTopNativeCopiedExternalInput432 L a)=
      centeredReplica L (actualOldPhysicalInsertedField432 V a):=by
  funext e
  unfold actualOldPhysicalInsertedField432 centeredReplica
  by_cases h:crosses L e.1 e.2
  · simp [rawTopNativeCopiedExternalInput432,h]
  · have hz:(fun c:Fin 3=>rawTopNativeCopiedExternalInput432 (n:=n) L a (e,c))=0:=by
      funext c
      change (if crosses L e.1 e.2 then a ((physicalParent (m:=m) L e.1,e.2),c) else 0)=0
      simp [h]
    simp [h,hz,actualOldFrameExpGroupZero432]

def rawTopNativeCopiedFineMarkPullback432(L:ℕ)(b:A):(C×ℝ)→L[ℝ](A×A):=
  LinearMap.toContinuousLinearMap {
    toFun:=fun p=>(rawTopNativeCopiedExternalInput432 L p.1,p.2•b)
    map_add':=by intro p q;ext <;>simp <;>ring
    map_smul':=by intro t p;ext <;>simp <;>ring }

theorem rawTopNativeCopiedFineMarkPullbackNorm432(L:ℕ)(b:A)(hb:‖b‖≤1):
    ‖rawTopNativeCopiedFineMarkPullback432 (m:=m) L b‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  change max ‖rawTopNativeCopiedExternalInput432 L p.1‖ ‖p.2•b‖≤1*max ‖p.1‖ ‖p.2‖
  rw [one_mul]
  apply max_le
  · exact (((rawTopNativeCopiedExternalInput432 L).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeCopiedExternalInputNorm432 L))).trans (le_max_left _ _)
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (le_max_right _ _)

theorem rawTopNativeCopiedFineMarkMixedWordExact432(L:ℕ)(V:Config m)(e:Link n)(b:A)
    (hb:∀l:Link n,l≠e→∀c:Fin 3,b (l,c)=0)(ds:List (RawTopNativePhysicalDescriptor432 n))(p:C×ℝ):
    rawTopNativeTwoStageWordMatrix432 (centeredReplica (n:=n) L V) ds (rawTopNativeCopiedFineMarkPullback432 L b p)=
      rawTopNativeTwoStageWordMatrix432 (centeredReplica L V) (rawTopNativeCopiedFineMarkDescriptors432 L e ds)
        (rawTopNativeCopiedFineMarkPullback432 L b p):=by
  let V':=centeredReplica (n:=n) L (actualOldPhysicalInsertedField432 V p.1)
  have he:actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V)
      (rawTopNativeCopiedFineMarkPullback432 L b p).1=V':=rawTopNativeCopiedExternalInsertion432 L V p.1
  have hmark:∀l:Link n,l≠e→∀c:Fin 3,(p.2•b) (l,c)=0:=by intro l hl c;simp [hb l hl c]
  rw [rawTopNativeTwoStageWordMatrixGroup432,rawTopNativeTwoStageWordMatrixGroup432]
  change fundamental ((ds.map (fun d=>rawTopNativeInsertedDescriptorGroup432
      (actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V) (rawTopNativeCopiedExternalInput432 L p.1)) d (p.2•b))).prod)=_
  rw [show actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V) (rawTopNativeCopiedExternalInput432 L p.1)=V' from he]
  -- Both sides are exactly the same actual one-stage inner word at V'.
  have h:=rawTopNativeCopiedFineMarkWord432 L (actualOldPhysicalInsertedField432 V p.1) e (p.2•b) hmark ds
  rw [rawTopNativeInsertedWordMatrixGroup432,rawTopNativeInsertedWordMatrixGroup432] at h
  change _=fundamental (((rawTopNativeCopiedFineMarkDescriptors432 L e ds).map (fun d=>rawTopNativeInsertedDescriptorGroup432
      (actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V) (rawTopNativeCopiedExternalInput432 L p.1)) d (p.2•b))).prod)
  rw [show actualOldPhysicalInsertedField432 (centeredReplica (n:=n) L V) (rawTopNativeCopiedExternalInput432 L p.1)=V' from he]
  exact h

theorem rawTopNativeCopiedFineMarkMixedWordUniform432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(n m:ℕ)[NeZero n][NeZero m],∀(L:ℕ)(V:Config m)(e:Link n)(b:ActualFrameInput n),
      ‖b‖≤1→(∀l:Link n,l≠e→∀c:Fin 3,b (l,c)=0)→∀ds:List (RawTopNativePhysicalDescriptor432 n),
      ∀p:ActualFrameInput m×ℝ,‖p‖≤1→∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k (rawTopNativeTwoStageWordMatrix432 (centeredReplica (n:=n) L V) ds∘
        rawTopNativeCopiedFineMarkPullback432 L b) p‖≤((3*(rawTopNativeCopiedFineMarkDescriptors432 L e ds).length:ℕ):ℝ)^k*D^k:=by
  obtain ⟨D,hD,hJ⟩:=rawTopNativeTwoStageWordUniformOrder432 K
  refine ⟨D,hD,?_⟩
  intro n m _ _ L V e b hb hmark ds p hp k hk
  let P:=rawTopNativeCopiedFineMarkPullback432 (m:=m) L b
  let r:=rawTopNativeCopiedFineMarkDescriptors432 L e ds
  have hP:‖P‖≤1:=rawTopNativeCopiedFineMarkPullbackNorm432 L b hb
  have hPp:‖P p‖≤1:=(P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hp)
  have he:(rawTopNativeTwoStageWordMatrix432 (centeredReplica (n:=n) L V) ds∘P)=
    rawTopNativeTwoStageWordMatrix432 (centeredReplica L V) r∘P:=by
      funext a;exact rawTopNativeCopiedFineMarkMixedWordExact432 L V e b hmark ds a
  rw [he]
  exact (rawTopNativeLocalLinearJetNormAt432 P hP _ p k
    ((rawTopNativeTwoStageWordSmooth432 (centeredReplica (n:=n) L V) r).contDiffAt.of_le (by simp))).trans
    (hJ n (centeredReplica (n:=n) L V) r (P p) hPp k hk)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkMixedWordExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkMixedWordUniform432
