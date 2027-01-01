import Step05ActualNativeCopiedFineMarkBasedBank432
import Step05ActualNativeUniformIFrameCompose432
import Step05ActualNativeLocalRootedJetPrice432
import Step05ActualNativeTwoStageActualPredictorModel432

/-! Exact true rooted physical model on sparse copied external and
independent scalar fine-mark chart. Actual retained complete pair
bank and retained preliminary route caps, and a true local ambient
completed Y branch, suffice for before-I/L derivative price. No
compact constant depending on I, no full fine ambient derivative.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualReplicaParent851 XuGap.ActualReplicaStraight851 XuGap.ActualReplicaPlaquette851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
open Filter
set_option maxHeartbeats 1000000

theorem rawTopNativeCopiedFineMarkRootedUniform432(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],∀(n m:ℕ)[NeZero n][NeZero m],
      ∀(L:ℕ)(V:Config m)(e:Link n)(b:ActualFrameInput n),‖b‖≤1→(∀l:Link n,l≠e→∀c:Fin 3,b (l,c)=0)→
      ∀(x:Site n)(lift:I→LiftVector)(σ:FrameOrder)(i0 i:I)(P:ℕ),
      (∀u v o,(rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable x lift σ) u v o)).length≤P)→
      (rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativePathDescriptors432 x (actualOrderedLiftRoute σ (lift i)))).length≤P→
      ∀ψ:ActualOldBasedMatrixBank432 I→FrameVec I,
      let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=m) L b
      let f:=rawTopNativeTwoStageActualBasedBank432 (centeredReplica (n:=n) L V) x lift σ∘Q
      ‖f 0-actualOldBasedFlatBank432‖<r→‖ψ (f 0)‖<r→ContDiffAt ℝ K ψ (f 0)→
      (∀ᶠ A in 𝓝 (f 0),actualOldBasedFrameY432 A (ψ A)=0)→
      let F:=rawTopNativeWeakRootedModel432 ψ (centeredReplica (n:=n) L V) x lift σ i0 i∘Q
      ContDiffAt ℝ K F 0∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k F 0‖≤(C*(1+P:ℝ))^k:=by
  obtain ⟨B,hB,hBank⟩:=rawTopNativeCopiedFineMarkBasedBankUniform432 K
  obtain ⟨r0,A,hr0,hA,hPsi⟩:=rawTopNativeUniformIFrameCompose432 K
  obtain ⟨D,hD,hWord⟩:=rawTopNativeCopiedFineMarkMixedWordUniform432 K
  obtain ⟨R,hR,hRoot⟩:=rawTopNativeLocalRootedJetPrice432 K
  let r:=min r0 1
  let C:ℝ:=R*3*(A*B+D)
  have hC:1≤C:=by unfold C;nlinarith [one_le_mul_of_one_le_of_one_le hA hB]
  refine ⟨r,C,lt_min hr0 zero_lt_one,hC,?_⟩
  intro I _ _ _ n m _ _ L V e b hb hmark x lift σ i0 i P hLen hRoute ψ Q f hAx hz hψ he F
  let U:=centeredReplica (n:=n) L V
  let Z:=ψ∘f
  let ds:=rawTopNativePathDescriptors432 x (actualOrderedLiftRoute σ (lift i))
  let W:=rawTopNativeTwoStageWordMatrix432 U ds∘Q
  let E:ℝ:=3*(B+D)*(1+P:ℝ)
  let G:ℝ:=3*(A*B+D)*(1+P:ℝ)
  have hG:1≤G:=by unfold G;nlinarith [one_le_mul_of_one_le_of_one_le hA hB,show 0≤(P:ℝ) by positivity]
  have hfs:ContDiffAt ℝ K f 0:=((rawTopNativeTwoStageActualBasedBankSmooth432 U x lift σ).comp Q.contDiff).contDiffAt.of_le (by simp)
  have hB0:1≤3*B*(1+P:ℝ):=by nlinarith [show 0≤(P:ℝ) by positivity]
  have hFjet(k:ℕ)(hk:1≤k)(hkK:k≤K):‖iteratedFDeriv ℝ k f 0‖≤(3*B*(1+P:ℝ))^k:=by
    refine (hBank I n m L V e b hb hmark x lift σ P hLen 0 (by simp) k hk hkK).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [show 0≤(P:ℝ) by positivity]
  have hZ:=hPsi I (ActualFrameInput m×ℝ) f 0 ψ (hAx.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _)) hfs hψ he
    (3*B*(1+P:ℝ)) hB0 hFjet
  have hW:ContDiffAt ℝ K W 0:=((rawTopNativeTwoStageWordSmooth432 U ds).comp Q.contDiff).contDiffAt.of_le (by simp)
  have hZj(k:ℕ)(hk:1≤k)(hkK:k≤K):‖iteratedFDeriv ℝ k Z 0‖≤G^k:=by
    refine (hZ.2 k hkK).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    unfold G
    nlinarith [mul_nonneg (show 0≤D by linarith) (show 0≤(P:ℝ) by positivity)]
  have hWj(k:ℕ)(hk:k≤K):‖iteratedFDeriv ℝ k W 0‖≤G^k:=by
    refine (hWord n m L V e b hb hmark ds 0 (by simp) k hk).trans ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hlen:((3*(rawTopNativeCopiedFineMarkDescriptors432 L e ds).length:ℕ):ℝ)≤3*(P:ℝ):=by exact_mod_cast (show 3*(rawTopNativeCopiedFineMarkDescriptors432 L e ds).length≤3*P from Nat.mul_le_mul_left 3 hRoute)
    refine (mul_le_mul_of_nonneg_right hlen (by linarith)).trans ?_
    unfold G
    nlinarith [mul_nonneg (show 0≤A*B by positivity) (show 0≤(P:ℝ) by positivity)]
  have h:=hRoot I (ActualFrameInput m×ℝ) Z W 0 i0 i hZ.1 (hz.le.trans (min_le_right _ _)) hW G hG hZj hWj
  refine ⟨h.1,?_⟩
  intro k hk
  have hCG:R*G=C*(1+P:ℝ):=by unfold C G;ring
  rw [←hCG]
  exact h.2 k hk

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedFineMarkRootedUniform432
