import TargetScheduleSuffix.Large

/-! One-loop spacing and the reference lengths in a K-step shift. These two coefficients have different values. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open Real

def gauge (L : ℝ) : ℝ := 11 / (3 * π^2) * log L
def total (L : ℝ) : ℝ := 3 / π^2 * log L

theorem gauge_pos {L : ℝ} (p : 1 < L) : 0 < gauge L :=
  mul_pos (by positivity) (Real.log_pos p)

theorem total_eq (L : ℝ) : total L = (9/11) * gauge L := by
  unfold total gauge
  ring

theorem choose_depth {L : ℝ} (p : 1 < L) (b : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ b+2 ≤ K * total L := by
  have t : 0 < total L := by rw [total_eq]; exact mul_pos (by norm_num) (gauge_pos p)
  obtain ⟨k,x⟩ := exists_nat_gt ((b+2) / total L)
  refine ⟨k+1,by omega,?_⟩
  push_cast
  linarith [(div_lt_iff₀ t).mp x]

theorem radius_small {x : ℝ} (z : 60 ≤ scale x) (p : 0 < x) : radius x ≤ x := by
  exact div_le_self p.le (one_le_pow₀ (by linarith))

theorem radius_move {x D : ℝ} (z : 60 ≤ scale x) (p : 0 < x) (d : 0 ≤ D) :
    radius (x+D) - radius x ≤ D / scale x ^ 30 := by
  simpa using (radius_bounds p z (le_add_of_nonneg_right d)).2

theorem radius_move_le {x D : ℝ} (z : 60 ≤ scale x) (p : 0 < x) (d : 0 ≤ D) :
    radius (x+D) - radius x ≤ D :=
  (radius_move z p d).trans (div_le_self d (one_le_pow₀ (by linarith)))

theorem radius_initial {x D : ℝ} (z : 60 ≤ scale x) (p : 0 < x) (d : 0 ≤ D)
    (k : D ≤ 4 * scale x ^ 30) : radius (x+D) ≤ radius x + 4 := by
  have a : 0 < scale x := by linarith
  linarith [(radius_move z p d).trans ((div_le_iff₀ (by positivity)).mpr k)]

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.gauge
#print axioms TargetScheduleSuffix.total
#print axioms TargetScheduleSuffix.gauge_pos
#print axioms TargetScheduleSuffix.total_eq
#print axioms TargetScheduleSuffix.choose_depth
#print axioms TargetScheduleSuffix.radius_small
#print axioms TargetScheduleSuffix.radius_move
#print axioms TargetScheduleSuffix.radius_move_le
#print axioms TargetScheduleSuffix.radius_initial
