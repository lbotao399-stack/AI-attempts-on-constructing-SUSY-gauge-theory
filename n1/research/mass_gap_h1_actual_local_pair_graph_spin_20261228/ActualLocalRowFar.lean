import XuGap.ActualOriginalLocalLinearWard
import XuGap.ActualPairShift
import XuGap.LocalTransport
noncomputable section
open Set Filter Topology Metric
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
theorem actualLocalRow_shift (O:Set Momentum) (p:Bool)
    (A:Module.End ℂ S.resolution.smooth) (hA:A∈actualLocalLinearRow X.fields O p) (x:Momentum):
    S.shiftCore x A∈actualLocalLinearRow X.fields (translated x O) p:=by
  induction hA using Submodule.span_induction with
  | mem A hA=>
    obtain ⟨i,f,hf,hfs,hpar,rfl⟩:=hA
    obtain ⟨u,hu,hus,he⟩:=translated_test x f hf
    have hh:S.shiftCore x (X.fields.smear i f).act=(X.fields.smear i u).act:=by
      apply LinearMap.ext
      intro v
      change S.translate x ((X.fields.smear i f).act (S.translate (-x) v))=(X.fields.smear i u).act v
      rw [←X.smear_shift x i f u hf hu he,show S.translate x (S.translate (-x) v)=v by simpa only [neg_neg] using S.translate_back (-x) v]
    rw [hh]
    apply Submodule.subset_span
    exact ⟨i,u,hu,hus.trans (fun y hy=>hfs hy),hpar,rfl⟩
  | zero=>
    unfold JointSpectrum.shiftCore
    simp
  | add A B _ _ hA hB=>
    rw [actualPairShiftCore_add]
    exact Submodule.add_mem _ hA hB
  | smul c A _ hA=>
    unfold JointSpectrum.shiftCore
    rw [mul_smul_comm,smul_mul_assoc]
    exact Submodule.smul_mem _ c hA

theorem actualLocalRow_farApart {O V:Set Momentum} (hO:IsCompact O) (hV:IsCompact V) (x:Momentum):
    ∀ᶠ n:ℕ in atTop,apart (translated (spaceRay n+x) O) V:=by
  obtain ⟨M,hM⟩:=hO.exists_bound_of_continuousOn (continuousOn_id (s:=O))
  obtain ⟨N,hN⟩:=hV.exists_bound_of_continuousOn (continuousOn_id (s:=V))
  filter_upwards [tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually (eventually_gt_atTop (3*(M+‖x‖+N)))] with n hn
  apply apart_mono (equal_time_balls (x:=spaceRay n) (y:=0) (r:=M+‖x‖) (s:=N) (by simp [spaceRay]) ?_)
  · intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    change y-(spaceRay n+x)∈O at hy
    calc
      _ = ‖(y-(spaceRay n+x))+x‖:=by congr 1;abel
      _ ≤ _ :=(norm_add_le _ _).trans (add_le_add_right (hM _ hy) _)
  · exact fun y hy=>Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact hN _ hy)
  · rw [sub_zero]
    exact hn.trans_le (by simpa [spaceRay] using PiLp.norm_apply_le (spaceRay n) 1)

theorem actualLocalRow_evenProduct_far {O V:Set Momentum} (hO:IsCompact O) (hV:IsCompact V)
    (A B W:Module.End ℂ S.resolution.smooth) (q:Bool)
    (hA:A∈actualLocalLinearRow X.fields O true) (hB:B∈actualLocalLinearRow X.fields O true)
    (hW:W∈actualLocalLinearRow X.fields V q) (x:Momentum):
    ∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (A*B)) W:=by
  filter_upwards [actualLocalRow_farApart hO hV x] with n hn
  rw [actualPairShiftCore_mul]
  have h1:=actualLocalLinearRow_pair X.fields hn true q (actualLocalRow_shift X O true A hA _) hW
  have h2:=actualLocalLinearRow_pair X.fields hn true q (actualLocalRow_shift X O true B hB _) hW
  unfold Commute SemiconjBy
  calc
    _ = S.shiftCore (spaceRay n+x) A*(S.shiftCore (spaceRay n+x) B*W):=by rw [mul_assoc]
    _ = actualParitySign true q • ((S.shiftCore (spaceRay n+x) A * W)*S.shiftCore (spaceRay n+x) B):=by
      rw [h2,mul_smul_comm];noncomm_ring
    _ = _ :=by
      rw [h1,smul_mul_assoc,smul_smul,actualParitySign_sq,one_smul]
      noncomm_ring
#print axioms XuGap.actualLocalRow_shift
#print axioms XuGap.actualLocalRow_farApart
#print axioms XuGap.actualLocalRow_evenProduct_far
end XuGap
