import HeldChart.Velocity
import HeldChart.Window

/-! A finite derivative bound on two original group elements suffices at every edge and every lattice size. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {x : E} {t D C : ℝ}

theorem finite_bounds {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Set F} (hc : IsCompact A)
    {f : F → G} (h : ContDiff ℝ ∞ f) (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ A, ∀ i ≤ K, ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
  have b (i : ℕ) : ∃ c : ℝ, ∀ y ∈ A, ‖iteratedFDeriv ℝ i f y‖ ≤ c := by
    have h₁ : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (i:ℕ∞) ≤ ⊤ from le_top)
    exact hc.exists_bound_of_continuousOn (h.continuous_iteratedFDeriv h₁).continuousOn
  choose c e using b
  refine ⟨1 + ∑ i ∈ Finset.range (K+1), |c i|,le_add_of_nonneg_right (by positivity),?_⟩
  intro y hy i hi
  exact (e i y hy).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |c i|) (fun _ _ => abs_nonneg (c _)) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)))

def read (p : Mat2 × Mat2) := logarithm (p.1 * adj p.2)

theorem read_actual (V U : SU2) :
    read (fundamental V,fundamental U) = logarithm (fundamental (V * U⁻¹)) := by
  change logarithm (fundamental V * (fundamental U).adjugate) = _
  rw [adjoint]
  rfl

theorem read_smooth : ContDiff ℝ ∞ read :=
  smooth_log.comp (contDiff_fst.mul ((adj.restrictScalars ℝ).contDiff.comp contDiff_snd))

theorem fixed_pair {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Mat2 × Mat2 → G} (h : ContDiff ℝ ∞ f) (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ V U : SU2, ∀ i ≤ K,
      ‖iteratedFDeriv ℝ i f (fundamental V, fundamental U)‖ ≤ C := by
  have c := isCompact_range continuous_input
  obtain ⟨C,le,b⟩ := finite_bounds (c.prod c) h K
  exact ⟨C,le,fun V U => b _ ⟨⟨V,rfl⟩,⟨U,rfl⟩⟩⟩

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.finite_bounds
#print axioms XuGap.HeldChart.read
#print axioms XuGap.HeldChart.read_actual
#print axioms XuGap.HeldChart.read_smooth
#print axioms XuGap.HeldChart.fixed_pair
