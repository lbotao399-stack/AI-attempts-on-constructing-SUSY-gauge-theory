import PositiveMass.Response

/-! Intersect finitely many open conditions and all running-coupling powers through the cutoff. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {cap : ℕ → ℝ} {A : ℕ → ℝ → Prop}

def checks (tr : Trajectory) (A : ℕ → ℝ → Prop) (N : ℕ) (m : ℝ) : Prop :=
  A N m ∧ ∀ i ≤ N, ∀ j ≤ N, m / tr.a N * tr.β i N ^ j ≤ tolerance N

theorem checks_near (tr : Trajectory) (h : ∀ N, ∀ᶠ m in 𝓝 (0:ℝ), A N m) (N : ℕ) :
    ∀ᶠ m in 𝓝 (0:ℝ), checks tr A N m := by
  refine (h N).and ?_
  refine (Set.finite_Iic N).eventually_all.mpr fun i _ =>
    (Set.finite_Iic N).eventually_all.mpr fun j _ => ?_
  have hc : Continuous fun m : ℝ => m / tr.a N * tr.β i N ^ j := by fun_prop
  exact (hc.tendsto 0).eventually (ge_mem_nhds (by simpa using tolerance_pos N))

theorem closed_interval (tr : Trajectory) (hc : ∀ N, 0 < cap N)
    (h : ∀ N, ∀ᶠ m in 𝓝 (0:ℝ), A N m) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < cap N ∧ ∀ m : ℝ, 0 ≤ m → m ≤ r → checks tr A N m := by
  obtain ⟨ε,he,he'⟩ := Metric.eventually_nhds_iff.mp (checks_near tr h N)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min he (hc N))
  refine ⟨r,hr,(lt_min_iff.mp hr').2,fun m hm hmr => he' ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hm]
  exact hmr.trans_lt (lt_min_iff.mp hr').1

theorem tolerance_limit : Tendsto tolerance atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := tolerance_small (half_pos hε)
  filter_upwards [eventually_ge_atTop j] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_pos (tolerance_pos N)]
  exact ((tolerance_le hN).trans hj).trans_lt (half_lt_self hε)

theorem decay {m : ℕ → ℕ → ℝ} (h₀ : ∀ i N, 0 ≤ m i N)
    (hs : ∀ i N, checks tr A N (m i N)) (i j : ℕ) :
    Tendsto (fun N => m i N / tr.a N * tr.β i N ^ j) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg
    (div_nonneg (h₀ i N) (tr.a_pos N).le) (pow_nonneg (tr.β_nonneg i N) j)) ?_ tolerance_limit
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with N hi hj
  exact (hs i N).2 i hi j hj

#print axioms PositiveMass.checks
#print axioms PositiveMass.checks_near
#print axioms PositiveMass.closed_interval
#print axioms PositiveMass.tolerance_limit
#print axioms PositiveMass.decay

end PositiveMass
end
