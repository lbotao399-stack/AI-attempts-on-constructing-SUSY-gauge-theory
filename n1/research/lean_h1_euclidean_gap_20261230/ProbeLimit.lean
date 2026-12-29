import SingleBound
import ReadRatio

/-!
# One adjacent-time quotient recovers the exact reduced step

No separability of states, uniqueness of the vacuum or gap is required.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {S : JointSpectrum H} {v : H}

theorem JointSpectrum.probe_active (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) : (S.buffer - S.cut 0) v ≠ 0 := by
  intro killed
  apply (not_le_of_gt (half_lt_self pos))
  apply JointSpectrum.bound_from_ratio hv (half_pos pos)
  intro n
  rw [iterRatio,pow_succ,ContinuousLinearMap.mul_apply,killed,map_zero,norm_zero,zero_div]
  exact (half_pos pos).le

theorem JointSpectrum.probe_norm_limit (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) :
    Tendsto (iterRatio (S.buffer - S.cut 0) v) atTop (𝓝 ‖S.buffer - S.cut 0‖) := by
  have active := JointSpectrum.probe_active hv pos
  let T := S.buffer - S.cut 0
  have mono := iterRatio_mono S.reduced_symm v active
  have b : BddAbove (range (iterRatio T v)) :=
    ⟨‖T‖,by rintro _ ⟨n,rfl⟩; exact iterRatio_le T v n⟩
  have first : 0 < iterRatio T v 0 := div_pos
    (iter_pos S.reduced_symm v active 1) (iter_pos S.reduced_symm v active 0)
  have lim : (⨆ n, iterRatio T v n) = ‖T‖ :=
    le_antisymm (ciSup_le (iterRatio_le _ _))
      (JointSpectrum.bound_from_ratio hv (first.trans_le (le_ciSup b 0)) (le_ciSup b))
  rw [← show (⨆ n, iterRatio T v n) = ‖S.buffer - S.cut 0‖ from lim]
  exact tendsto_atTop_ciSup mono b

theorem JointSpectrum.probe_ratio_limit (hv : v ∈ S.bottomProbes)
    (pos : 0 < ‖S.buffer - S.cut 0‖) :
    Tendsto (S.readRatio v) atTop (𝓝 (‖S.buffer - S.cut 0‖ ^ 2)) := by
  simp_rw [funext (S.readRatio_eq v)]
  exact ((JointSpectrum.probe_norm_limit hv pos).comp (tendsto_add_atTop_nat 1)).pow 2

#print axioms XuGap.JointSpectrum.probe_active
#print axioms XuGap.JointSpectrum.probe_norm_limit
#print axioms XuGap.JointSpectrum.probe_ratio_limit
end XuGap
