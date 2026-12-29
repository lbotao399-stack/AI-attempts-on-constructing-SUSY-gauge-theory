import XuGap.ActualU03UniformFit948

/-! Original fixed displacement analytic family. Uniform convergence
from the same finite actual coupling history, not a pointwise
choice whose analytic dependence is left implicit. -/
noncomputable section
namespace XuGap.ActualU03HolomorphicFit948
open Set Filter Topology Metric
open scoped BigOperators
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03Ray948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
variable {N:ℕ}

theorem iter_uniform (P:OriginalFit N)
    (hself:∀ δ∈targetDisk P,MapsTo (phi P.c δ P.delta) (box P.c P.R) (box P.c P.R))
    (hlip:∀ δ∈targetDisk P,∀ b∈box P.c P.R,∀ b'∈box P.c P.R,
      ‖phi P.c δ P.delta b-phi P.c δ P.delta b'‖≤(1/400:ℝ)*‖b-b'‖) :
    TendstoUniformlyOn (iter P) (solved P) atTop (targetDisk P) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hpow:Tendsto (fun n:ℕ=>(1/400:ℝ)^n*P.r N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/400) (by norm_num : (1/400:ℝ)<1)).mul_const (P.r N)
  filter_upwards [hpow.eventually (eventually_lt_nhds hε)] with n hn
  intro δ hδ
  rw [dist_eq_norm,norm_sub_rev]
  have hd:‖δ‖≤P.r 0/8:=(by simpa [targetDisk,mem_ball,dist_zero_right] using hδ : ‖δ‖<P.r 0/8).le
  exact (uniform_error P δ hd (hself δ hδ) (hlip δ hδ) n).trans_lt hn

theorem fitted_holomorphic (P:OriginalFit N)
    (hself:∀ δ∈targetDisk P,MapsTo (phi P.c δ P.delta) (box P.c P.R) (box P.c P.R))
    (hlip:∀ δ∈targetDisk P,∀ b∈box P.c P.R,∀ b'∈box P.c P.R,
      ‖phi P.c δ P.delta b-phi P.c δ P.delta b'‖≤(1/400:ℝ)*‖b-b'‖)
    (hiter:∀ n,DifferentiableOn ℂ (iter P n) (targetDisk P)) :
    DifferentiableOn ℂ (solved P) (targetDisk P) :=
  (iter_uniform P hself hlip).tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall hiter) isOpen_ball

end XuGap.ActualU03HolomorphicFit948
end
#print axioms XuGap.ActualU03HolomorphicFit948.iter_uniform
#print axioms XuGap.ActualU03HolomorphicFit948.fitted_holomorphic
