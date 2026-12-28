import XuGap.SectorCharges

/-!
# A fixed Ward radius on a whole local region

The ordinary translation law may start at a different radius for
every test. Use it at a larger radius with the time profile kept
fixed. The difference of spatial cutoffs is causally disjoint from
the tested region. This gives a single radius for taking a point limit.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

open MeasureTheory

variable {K : Set Momentum} {t R r : ℝ}

theorem stress_strip (hr : r < R) :
    apart {x | |timePart x| ≤ R ∧ 2*R ≤ ‖spatialPart x‖} (localCone r) := by
  rintro x ⟨ht,hs⟩ y hy
  change ‖timePart y‖ + ‖spatialPart y‖ ≤ r at hy
  have h : ‖timePart x‖ ≤ R := ht
  have hlt : ‖timePart (x-y)‖ < ‖spatialPart (x-y)‖ := by
    rw [map_sub,map_sub]
    linarith [norm_sub_le (timePart x) (timePart y),
      norm_sub_norm_le (spatialPart x) (spatialPart y)]
  have he : ‖x-y‖^2 = ‖timePart (x-y)‖^2 + ‖spatialPart (x-y)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  have e : (x 0-y 0)^2 = ‖timePart (x-y)‖^2 := (sq_abs _).symm
  rw [he,e,two_mul]
  exact add_lt_add_left (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)) _

theorem theta_strip (hr : 0 < R) : InStrip R (hookD 0 (hookTheta R)) := by
  intro x hx
  rw [hookD_theta,if_pos rfl,(hookStep_const hr hx).deriv_eq,deriv_const']

theorem stress_difference (hr : 0 < R) (ht : R ≤ t) :
    tsupport (hookChi R * hookD 0 (hookTheta R) - hookChi t * hookD 0 (hookTheta R)).val ⊆
      {x | |timePart x| ≤ R ∧ 2*R ≤ ‖spatialPart x‖} := by
  apply closure_minimal _ ((isClosed_le timePart.continuous.abs continuous_const).inter
    (isClosed_le continuous_const spatialPart.continuous.norm))
  intro x hx
  change (hookChi R).val x * (hookD 0 (hookTheta R)).val x -
    (hookChi t).val x * (hookD 0 (hookTheta R)).val x ≠ 0 at hx
  constructor
  · exact le_of_not_gt fun h => hx (by rw [theta_strip hr _ h,mul_zero,mul_zero,sub_self])
  · exact le_of_not_gt fun h => hx (by rw [hookChi_one hr x h.le,
      hookChi_one (hr.trans_le ht) x (by linarith),sub_self])

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  {B : RaisedStress M K} {P : HookIdx → M}

theorem StressLaw.narrow (hp : StressLaw B P t) (hr : 0 < R) (ht : R ≤ t) (j : HookIdx) :
    B.T j 0 (hookChi t * hookD 0 (hookTheta R)) = P j := by
  have ht' := hr.trans_le ht
  apply hp (deriv (hookStep R)) (fun y => hookWall (t⁻¹ • y)) _ _ _ (hookStep_mass hr) _ _ _ _ j
  · exact ((hookStep_smooth R).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · exact (hookWall.contDiff (n := ⊤)).comp (contDiff_const.smul contDiff_id)
  · intro x hx
    rw [(hookStep_const hr (ht.trans_lt hx)).deriv_eq,deriv_const']
  · intro y hy
    apply hookWall.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ht']
    change _ ≤ t * 2
    rwa [mul_comm t]
  · intro y hy
    apply hookWall.zero_of_le_dist
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ ht']
    change t * 3 ≤ _
    rwa [mul_comm t]
  · intro x
    change (hookChi t).val x * (hookD 0 (hookTheta R)).val x = _
    rw [hookChi_apply,hookD_theta,if_pos rfl]

theorem fixed_stress (hp : ∀ᶠ t in atTop, StressLaw B P t) (hr : 0 < R)
    (hk : K ⊆ localCone r) (hR : r < R) (j : HookIdx) :
    B.T j 0 (hookChi R * hookD 0 (hookTheta R)) = P j := by
  obtain ⟨t,hp',ht⟩ := (hp.and (eventually_ge_atTop R)).exists
  have h1 := hookChi_compact hr (theta_strip hr)
  have h2 := hookChi_compact (hr.trans_le ht)
    (show InStrip t (hookD 0 (hookTheta R)) from fun x hx => theta_strip hr x (ht.trans_lt hx))
  have h := B.locality j 0
    (hookChi R * hookD 0 (hookTheta R) - hookChi t * hookD 0 (hookTheta R))
    (by rw [sub_eq_add_neg]; exact h1.add h2.neg')
    (fun x hx y hy => stress_strip hR x (stress_difference hr ht hx) y (hk hy))
  rw [map_sub,sub_eq_zero,hp'.narrow hr ht] at h
  exact h

#print axioms XuGap.stress_strip
#print axioms XuGap.theta_strip
#print axioms XuGap.stress_difference
#print axioms XuGap.StressLaw.narrow
#print axioms XuGap.fixed_stress

end XuGap
