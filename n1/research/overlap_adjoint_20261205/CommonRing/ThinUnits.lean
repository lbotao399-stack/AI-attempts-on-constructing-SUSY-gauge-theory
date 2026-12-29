import CommonRing.ThinLimit

/-! External field readings in Curl §5. It suffices to control one nonzero
fixed reading after projecting out lower weights. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {D : Type} {l : Filter D} {M : D → ℝ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {x : V} {b : D → ℂ} {t : ℝ}

structure ThinUnits (l : Filter D) (M : D → ℝ) (x : V) (b : D → ℂ) (t : ℝ) where
  trace : V →ₗ[ℂ] ℂ
  seen : trace x ≠ 0
  converted : D → V
  change : ∀ᶠ n in l, x = b n • converted n
  C : ℝ
  positive : 0 < C
  bound : ∀ᶠ n in l, ‖trace (converted n)‖ ≤ C * M n ^ t

variable (T : ThinUnits l M x b t)

include T in
theorem ThinUnits.nonzero : x ≠ 0 := by
  intro h
  exact T.seen ((congrArg T.trace h).trans (map_zero _))

include T in
theorem ThinUnits.lower (hM : Tendsto M l atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in l, c * M n ^ (-t) ≤ ‖b n‖ := by
  refine ⟨‖T.trace x‖ / T.C,div_pos (norm_pos_iff.mpr T.seen) T.positive,?_⟩
  filter_upwards [T.change,T.bound,hM.eventually (eventually_gt_atTop 0)] with n e h hn
  rw [Real.rpow_neg hn.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    div_le_iff₀ T.positive,congrArg T.trace e,map_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

#print axioms XuGap.NativeSchwartz.ThinUnits
#print axioms XuGap.NativeSchwartz.ThinUnits.nonzero
#print axioms XuGap.NativeSchwartz.ThinUnits.lower
end XuGap.NativeSchwartz
