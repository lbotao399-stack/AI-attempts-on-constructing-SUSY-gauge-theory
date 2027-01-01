import Step05ActualNativeTwoStageBasedPairRead432
import Step05ActualNativeFinitePiJetCap432
import Step05ActualNativeCopiedFineMarkMixedPath432

/-! Actual copied coarse external / independent one-hot fine inner
full based matrix bank. Only live crossing or true marked stored
occurrences are charged, preserving the exact ordered word. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualReplicaParent851 XuGap.ActualReplicaStraight851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology

theorem rawTopNativeCopiedFineMarkBasedBankUniform432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],∀(n m:ℕ)[NeZero n][NeZero m],∀(L:ℕ)(V:Config m)(e:Link n)(b:ActualFrameInput n),
      ‖b‖≤1→(∀l:Link n,l≠e→∀c:Fin 3,b (l,c)=0)→∀r:Site n,
      ∀lift:I→LiftVector,∀σ:FrameOrder,∀P:ℕ,
      (∀x u o,(rawTopNativeCopiedFineMarkDescriptors432 L e
        (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o)).length≤P)→
      ∀a:ActualFrameInput m×ℝ,‖a‖≤1→∀k:ℕ,1≤k→k≤K→
      ‖iteratedFDeriv ℝ k (rawTopNativeTwoStageActualBasedBank432 (centeredReplica (n:=n) L V) r lift σ∘
        rawTopNativeCopiedFineMarkPullback432 L b) a‖≤(D*(3*P:ℝ))^k:=by
  classical
  obtain ⟨B,hB,hJet⟩:=rawTopNativeCopiedFineMarkMixedWordUniform432 K
  let E:=1+∑i:Fin 2,∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖
  have hE:1≤E:=by
    unfold E
    have hh:0≤∑i:Fin 2,∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖:=
      Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>norm_nonneg (rawTopNativeMat2EntryCLM432 i j)))
    linarith
  refine ⟨E*B,by nlinarith,?_⟩
  intro I hI hI0 hID n m hn hm L V e b hb hmark r lift σ P hLen a ha k hk1 hk
  let U:=centeredReplica (n:=n) L V
  let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=m) L b
  let G:=rawTopNativeTwoStageActualBasedBank432 U r lift σ∘Q
  have hG:ContDiff ℝ ⊤ G:=(rawTopNativeTwoStageActualBasedBankSmooth432 U r lift σ).comp Q.contDiff
  let C:ℝ:=(E*B*(3*P:ℝ))^k
  have hCn:0≤C:=by unfold C;positivity
  apply rawTopNativeFinitePiJetCap432 _ k a C hCn (hG.of_le (by simp))
  intro x
  apply rawTopNativeFinitePiJetCap432 _ k a C hCn
    ((contDiff_pi.mp (hG) x).of_le (by simp))
  intro u
  apply rawTopNativeFinitePiJetCap432 _ k a C hCn
    ((contDiff_pi.mp (contDiff_pi.mp (hG) x) u).of_le (by simp))
  intro o
  apply rawTopNativeFinitePiJetCap432 _ k a C hCn
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (hG) x) u) o).of_le (by simp))
  intro i
  apply rawTopNativeFinitePiJetCap432 _ k a C hCn
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (hG) x) u) o) i).of_le (by simp))
  intro j
  let f:ActualFrameInput m×ℝ→Mat2:=fun a=>actualFramePairMatrix (actualOldPhysicalInsertedField432 U (Q a).1) (actualOrderedFrameTable r lift σ) (Q a).2 x u o
  let J:=rawTopNativeMat2EntryCLM432 i j
  change ‖iteratedFDeriv ℝ k (J∘f) a‖≤C
  have hf:ContDiff ℝ ⊤ f:=by
    unfold f
    simp_rw [rawTopNativeTwoStageBasedPairRead432 U r lift σ x u o]
    exact (rawTopNativeTwoStageWordSmooth432 U _).comp Q.contDiff
  have hh:=J.norm_iteratedFDeriv_comp_left hf.contDiffAt (x:=a) (n:=k) (by simp)
  refine hh.trans ?_
  have hL:‖J‖≤E:=by
    have h1:‖rawTopNativeMat2EntryCLM432 i j‖≤∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖:=
      Finset.single_le_sum (f:=fun j:Fin 2=>‖rawTopNativeMat2EntryCLM432 i j‖) (fun k _=>norm_nonneg (rawTopNativeMat2EntryCLM432 i k)) (Finset.mem_univ j)
    have h2:(∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖)≤∑i:Fin 2,∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖:=
      Finset.single_le_sum (f:=fun i:Fin 2=>∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖) (fun i _=>Finset.sum_nonneg (fun j _=>norm_nonneg (rawTopNativeMat2EntryCLM432 i j))) (Finset.mem_univ i)
    unfold E J
    linarith [h1.trans h2]
  let ds:=rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o
  let rs:=rawTopNativeCopiedFineMarkDescriptors432 L e ds
  have hlen:rs.length≤P:=hLen x u o
  have hPath:‖iteratedFDeriv ℝ k f a‖≤((3*rs.length:ℕ):ℝ)^k*B^k:=by
    unfold f
    simp_rw [rawTopNativeTwoStageBasedPairRead432 U r lift σ x u o]
    exact hJet n m L V e b hb hmark ds a ha k hk
  have hLen':((3*rs.length:ℕ):ℝ)^k*B^k≤(3*P*B)^k:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hh:((3*rs.length:ℕ):ℝ)≤3*(P:ℝ):=by exact_mod_cast (show 3*rs.length≤3*P by omega)
    exact mul_le_mul_of_nonneg_right hh (by linarith)
  have hEk:E≤E^k:=by
    calc E=E^1:=by simp
         _≤E^k:=pow_le_pow_right₀ hE hk1
  calc
    _≤E*((3*P*B)^k):=mul_le_mul hL (hPath.trans hLen') (norm_nonneg _) (by linarith)
    _≤E^k*((3*P*B)^k):=mul_le_mul_of_nonneg_right hEk (by positivity)
    _=C:=by unfold C;rw [←mul_pow];congr 1;ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkBasedBankUniform432
