import LatticeGap.Final

/-! Trajectories: the lattices grow, and trajectories and renormalizations exist. -/

noncomputable section
open scoped Topology
open Filter

namespace LatticeGap

namespace Trajectory
variable (tr : Trajectory)

theorem side_pos (i : ℕ) : 0 < tr.side i := by
  rw [← tr.lattice_side i 0]
  have := (tr.lattice i 0).lower
  exact mul_pos (by exact_mod_cast (by omega : 0 < (tr.lattice i 0).n)) (tr.a_pos 0)

theorem sites_unbounded (i : ℕ) : Tendsto (fun N => (tr.size i N : ℝ)) atTop atTop := by
  have h : (fun N => (tr.size i N : ℝ)) = fun N => tr.side i * (tr.a N)⁻¹ := by
    funext N
    rw [← tr.lattice_side i N, mul_assoc, mul_inv_cancel₀ (tr.a_pos N).ne', mul_one]
  rw [h]
  refine Tendsto.const_mul_atTop (tr.side_pos i) ?_
  exact tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨tr.a_lim, Eventually.of_forall tr.a_pos⟩)

/-- No spacing occurs for infinitely many cutoffs. -/
theorem not_repeated : ¬ ∃ (c : ℝ) (s : ℕ → ℕ), StrictMono s ∧ ∀ N, tr.a (s N) = c := by
  rintro ⟨c, s, hs, h⟩
  have h1 := tr.a_lim.comp hs.tendsto_atTop
  have h2 : tr.a ∘ s = fun _ => c := funext h
  rw [h2] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  exact (tr.a_pos (s 0)).ne' ((h 0).trans this)

theorem not_constant : ¬ ∃ c, ∀ N, tr.a N = c :=
  fun ⟨c, h⟩ => tr.not_repeated ⟨c, id, strictMono_id, h⟩

/-- The physical volume of the box, at every cutoff, tends to infinity with the period. -/
theorem volume_unbounded (N : ℕ → ℕ) :
    Tendsto (fun i => ((tr.size i (N i) : ℝ) * tr.a (N i)) ^ 4) atTop atTop := by
  simp only [Trajectory.size, tr.lattice_side]
  exact (tendsto_pow_atTop (by norm_num)).comp tr.side_lim

end Trajectory

/-- Spacing `2^{-N}`, side `2^{i+1}`, one-loop coupling, mass zero. -/
def dyadic : Trajectory where
  a N := (1 / 2) ^ N
  a_pos N := by positivity
  a_lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  side i := 2 ^ (i + 1)
  side_lim := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
  lattice i N := ⟨2 ^ (i + N + 1), by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (i + N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega),
    by rw [pow_succ]; exact even_two.mul_left _⟩
  lattice_side i N := by
    push_cast
    rw [show i + N + 1 = (i + 1) + N by ring, pow_add _ (i + 1) N, mul_assoc, ← mul_pow]
    norm_num
  β _ N := max 0 (3 / Real.pi ^ 2 * Real.log (1 / (1 / 2) ^ N))
  β_nonneg _ _ := le_max_left _ _
  β_run _ := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h : 0 < Real.log (1 / (1 / 2 : ℝ) ^ N) := by
      apply Real.log_pos
      rw [one_div, ← inv_pow]
      exact one_lt_pow₀ (by norm_num) (by omega)
    rw [max_eq_right (by positivity), mul_div_assoc, div_self h.ne', mul_one]
  m _ _ := 0
  m_nonneg _ _ := le_rfl
  m_lim _ _ := by simp

theorem dyadic_massless : dyadic.Massless := fun _ _ => rfl

theorem trajectory_nonempty : Nonempty Trajectory := ⟨dyadic⟩

theorem trajectory_massless : ∃ tr : Trajectory, tr.Massless := ⟨dyadic, dyadic_massless⟩

theorem renormalization_nonempty (tr : Trajectory) : Nonempty (Renormalization tr) :=
  ⟨{ ren := fun _ _ => 0
     ren_dim := fun _ _ _ _ _ _ => zero_mem _
     ren_bound := fun _ _ _ _ _ _ _ => ⟨0, fun _ _ => by simp [coeff]⟩ }⟩

end LatticeGap
