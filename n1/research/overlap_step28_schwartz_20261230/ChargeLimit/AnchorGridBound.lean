import ChargeLimit.AnchorGrid

/-! Entry errors at ten substitutions give a bound for every trial, without restricting its norm. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

variable {F : Fit → ℂ} {δ : ℝ}

theorem grid_estimate (h : Quadratic F) (hg : Grid F δ) (x : Fit) :
    ‖F x‖ ≤ δ + 36 * δ * ‖x‖^2 := by
  obtain ⟨c,K,rfl⟩ := h
  have hc := hg.1
  rw [at_zero] at hc
  have hb : ‖bil K x x‖ ≤ 36 * δ * ‖x‖^2 := by
    have he (i j : Fin 3) :
        ‖star (x i) * x j * K i j‖ ≤ ‖x‖ * ‖x‖ * (4 * δ) := by
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul (mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j)
        (norm_nonneg _) (norm_nonneg _)) (coefficient hg i j) (norm_nonneg _)
        (by positivity)
    unfold bil
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖x‖ * ‖x‖ * (4 * δ) := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun j _ => he i j
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  exact (norm_add_le _ _).trans (add_le_add hc hb)

theorem grid_root (h : Quadratic F) (hg : Grid F (δ^2)) (x : Fit) :
    ‖F x‖ ≤ (δ * (1 + 6 * ‖x‖))^2 := by
  refine (grid_estimate h hg x).trans ?_
  nlinarith [mul_nonneg (sq_nonneg δ) (norm_nonneg x)]

end ChargeLimit.Stability
