import ChargeLimit.TransportSchedule

/-! The first weight tends to the inverse square root of two. The divided physical current tends to the classical row in bare units. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {ι : Type*} {l : Filter ι} {a : ι → Run}

namespace Schedule

theorem q (h : Schedule l a) : Tendsto (fun i => (a i).q) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h.total
  exact Eventually.of_forall fun _ =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem first (h : Schedule l a) : Tendsto (fun i => primary (a i).w) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h.total
  exact Eventually.of_forall fun _ =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem second (h : Schedule l a) : Tendsto (fun i => secondary (a i).w) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h.total
  exact Eventually.of_forall fun _ => le_add_of_nonneg_left
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem weight (h : Schedule l a) :
    Tendsto (fun i => k (a i).q) l (𝓝 (1/Real.sqrt 2)) := by
  have ht := (((h.q.norm.pow 2).const_add 1).sqrt)
  rw [norm_one,one_pow,one_add_one_eq_two] at ht
  exact tendsto_const_nhds.div ht (by positivity)

theorem survivor (h : Schedule l a) : ∀ᶠ i in l, (a i).normalized 4 = 0 ∧
    1/2 ≤ k (a i).q ∧ 1/4 ≤ ‖primary (a i).normalized‖ := by
  filter_upwards [h.fit] with _ he
  exact ⟨he.fit_last,he.k_lower,he.coefficient⟩

end Schedule

end ChargeLimit.Transport
