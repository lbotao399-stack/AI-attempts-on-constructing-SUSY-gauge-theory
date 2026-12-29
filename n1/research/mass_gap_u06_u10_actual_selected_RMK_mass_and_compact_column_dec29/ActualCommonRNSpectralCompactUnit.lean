import XuGap.ActualCommonRNSpectralCompactMember
noncomputable section
open Set Filter Topology
open scoped CompactlySupported
namespace XuGap
/-- Concrete monotone compact approximate unit for actual four-momentum. -/
def actualCompactUnit (n:ℕ):C_c(FourMomentum,ℝ) where
  toContinuousMap:=⟨fun p=>max 0 (min 1 ((n:ℝ)+1-‖p‖)),by fun_prop⟩
  hasCompactSupport':=by
    apply HasCompactSupport.intro (isCompact_closedBall (0:FourMomentum) ((n:ℝ)+1))
    intro p hp
    change max 0 (min 1 ((n:ℝ)+1-‖p‖))=0
    have h: (n:ℝ)+1<‖p‖:=by simpa [Metric.mem_closedBall,dist_zero_right,not_le] using hp
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
theorem actualCompactUnit_pos (n:ℕ) (p:FourMomentum):0≤actualCompactUnit n p:=le_max_left _ _
theorem actualCompactUnit_le (n:ℕ) (p:FourMomentum):actualCompactUnit n p≤1:=
  max_le (by norm_num) (min_le_left _ _)
theorem actualCompactUnit_mono : Monotone fun n p=>actualCompactUnit n p:=by
  intro n m h p
  change max 0 (min 1 ((n:ℝ)+1-‖p‖))≤max 0 (min 1 ((m:ℝ)+1-‖p‖))
  have hh:(n:ℝ)≤m:=by exact_mod_cast h
  exact max_le_max_left _ (min_le_min_left _ (by linarith))
theorem actualCompactUnit_eventual (p:FourMomentum):∀ᶠ n in atTop,actualCompactUnit n p=1:=by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖p‖)] with n hn
  change max 0 (min 1 ((n:ℝ)+1-‖p‖))=1
  rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
#print axioms XuGap.actualCompactUnit_eventual
#print axioms XuGap.actualCompactUnit_mono
end XuGap
