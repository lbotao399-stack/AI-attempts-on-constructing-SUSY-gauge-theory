import TimeClustering

/-!
# What the real-time limit cannot give

For each vector the distance to the full ground projection is
constant, even though all the connected matrix entries go to zero.
-/
noncomputable section
open Filter Topology
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem JointSpectrum.translation_distance (x : FourMomentum) (w : H) :
    dist (S.U x w) (S.cut 0 w) = dist w (S.cut 0 w) := by
  have e : S.U x (S.cut 0 w) = S.cut 0 w := S.fixed_of_ground ((S.cut_band _).idem _) x
  rw [dist_eq_norm,dist_eq_norm,← S.unitary x (w - S.cut 0 w),map_sub,e]

theorem JointSpectrum.time_strong_iff (w : H) :
    Tendsto (fun t : ℝ => S.U (t,0) w) (cocompact ℝ) (𝓝 (S.cut 0 w)) ↔
      S.cut 0 w = w := by
  constructor
  · intro h
    have lim := h.dist (tendsto_const_nhds (x := S.cut 0 w))
    simp only [S.translation_distance,dist_self] at lim
    exact (dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds lim)).symm
  · intro e
    simp only [e, S.fixed_of_ground e]
    exact tendsto_const_nhds

#print axioms XuGap.JointSpectrum.translation_distance
#print axioms XuGap.JointSpectrum.time_strong_iff
end XuGap
