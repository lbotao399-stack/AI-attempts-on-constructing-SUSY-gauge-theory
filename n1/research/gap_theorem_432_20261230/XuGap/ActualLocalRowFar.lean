import XuGap.ActualOriginalLocalLinearWard
import XuGap.ActualPairShift

noncomputable section

open Set Filter Topology Metric

open scoped InnerProductSpace

namespace XuGap

variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)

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
      _ ≤ _ :=(norm_add_le _ _).trans (add_le_add_left (hM _ hy) _)
  · exact fun y hy=>Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact hN _ hy)
  · rw [sub_zero]
    exact hn.trans_le (by simpa [spaceRay] using PiLp.norm_apply_le (spaceRay n) 1)

end XuGap
