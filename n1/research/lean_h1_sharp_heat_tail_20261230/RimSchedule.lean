import RimWeight

/-!
# A diagonal time schedule for countably many rates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

def barrier (n : ℕ) : ℝ := (weight n).toReal * Real.exp (-1)

theorem barrier_pos (n : ℕ) : 0 < barrier n :=
  mul_pos (ENNReal.toReal_pos (weight_pos n).ne' (weight_finite n)) (Real.exp_pos _)

theorem schedule {r : ℕ → ℝ → ℝ} (hr : ∀ k, Tendsto (r k) atTop (𝓝 0)) :
    ∃ A : ℕ → ℝ, (∀ n : ℕ, (n:ℝ)+1 ≤ A n) ∧
    ∀ (n : ℕ) (t : ℝ), A n ≤ t → ∀ k : ℕ, k ≤ n → ((n:ℝ)+1) * |r k t| < barrier (n+1) := by
  have a (n : ℕ) : ∀ᶠ t in (atTop : Filter ℝ),
      ∀ k ∈ Iic n, ((n:ℝ)+1) * |r k t| < barrier (n+1) := by
    apply (Filter.eventually_all_finite (finite_Iic n)).2
    intro k _
    have z : Tendsto (fun t => ((n:ℝ)+1) * |r k t|) atTop (𝓝 0) := by
      simpa using (hr k).abs.const_mul ((n:ℝ)+1)
    exact z.eventually (gt_mem_nhds (barrier_pos _))
  choose B b using fun n => eventually_atTop.1 (a n)
  exact ⟨fun n => max ((n:ℝ)+1) (B n),fun _ => le_max_left _ _,
    fun n t ht k hk => b n t (le_trans (le_max_right _ _) ht) k hk⟩

#print axioms GoT.SlowEdge.barrier
#print axioms GoT.SlowEdge.barrier_pos
#print axioms GoT.SlowEdge.schedule
end GoT.SlowEdge
