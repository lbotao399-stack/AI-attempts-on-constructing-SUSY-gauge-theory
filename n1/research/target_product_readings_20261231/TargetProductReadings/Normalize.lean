import TargetProductReadings.Boxes
import TargetProductReadings.ShiftGauge

/-! One positive normalizing factor for all positions and frequencies. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E] {k : ℕ} {D : Box k}

theorem common_factor {u : E → Factors k}
    (hu : ∀ i s, Grows (fun ξ => gauge s (u ξ i)))
    (s : Fin k → Orders) {r : Fin k → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ a : E → ℝ, Grows a ∧ (∀ ξ, 0 < a ξ) ∧
      ∀ ξ i, gauge (s i) ((a ξ : ℂ)⁻¹ • u ξ i) < r i := by
  let F (i : Fin k) (ξ : E) := gauge (s i) (u ξ i) / r i
  have hp (ξ : E) (i) (_ : i ∈ Finset.univ) : 0 ≤ F i ξ :=
    div_nonneg (apply_nonneg _ _) (hr i).le
  let a : E → ℝ := fun ξ => 1 + ∑ i, F i ξ
  have hg : Grows a := (grows_const 1).add
    (grows_sum _ (F := F) fun i _ => (hu i (s i)).divConst (hr i))
  have ha (ξ) : 0 < a ξ := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (hp ξ))
  refine ⟨a,hg,ha,fun ξ i => ?_⟩
  have hl : F i ξ < a ξ := lt_of_le_of_lt (Finset.single_le_sum (hp ξ) (Finset.mem_univ i))
    (lt_add_of_pos_left _ zero_lt_one)
  rw [map_smul_eq_mul,norm_inv,Complex.norm_of_nonneg (ha ξ).le,inv_mul_lt_iff₀ (ha ξ)]
  exact (div_lt_iff₀ (hr i)).mp hl

theorem tensor_rescale (u : Factors k) (c : ℂ) :
    Boundary.tensor (c • u) = (c^k) • Boundary.tensor u := by
  ext1 y
  simp only [Boundary.tensor_apply,Pi.smul_apply,smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end
end TargetReconstruction.UniformOrder
