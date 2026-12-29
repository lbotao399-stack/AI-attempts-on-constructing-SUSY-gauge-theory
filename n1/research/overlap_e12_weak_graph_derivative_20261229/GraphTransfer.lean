import PathVariation

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000

open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- A finite basis estimate with no factor from the output dimension. -/
theorem finite_frame (v : ι → E) (C : ι → ℝ) (m : ℝ)
    (h : ∀ i, ‖v i‖ ≤ C i * m) : ‖∑ i, v i‖ ≤ (∑ i, C i) * m := by
  rw [sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => h i)

theorem derivative_price (v d v' d' : E) (C ε : ℝ) (hc : 0 ≤ C)
    (hd : ‖d'‖ ≤ C * ‖v'‖) (he : ‖v - v'‖ + ‖d - d'‖ ≤ ε) :
    ‖d‖ ≤ C * ‖v‖ + (1+C) * ε := by
  have a : ‖v'‖ ≤ ‖v‖ + ‖v - v'‖ := by
    have h := norm_sub_le v (v - v')
    rwa [sub_sub_cancel] at h
  have b : ‖d‖ ≤ ‖d'‖ + ‖d - d'‖ := by
    have h := norm_sub_le d' (d' - d)
    rwa [sub_sub_cancel, norm_sub_rev d' d] at h
  have h1 := norm_nonneg (v-v')
  have h2 := norm_nonneg (d-d')
  linarith [mul_le_mul_of_nonneg_left a hc, mul_le_mul_of_nonneg_left he hc,
    mul_nonneg hc h2]

/-- The signed replacement is summed before estimating the norm of the main term. -/
theorem sum_price (v d v' d' : ι → E) (C : ℝ) (ε : ι → ℝ) (hc : 0 ≤ C)
    (hd : ‖∑ i, d' i‖ ≤ C * ‖∑ i, v' i‖)
    (he : ∀ i, ‖v i - v' i‖ + ‖d i - d' i‖ ≤ ε i) :
    ‖∑ i, d i‖ ≤ C * ‖∑ i, v i‖ + (1+C) * ∑ i, ε i := by
  refine derivative_price _ _ _ _ _ _ hc hd ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  have a := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_add_distrib] at a
  exact (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans a

/-- A short coordinate is isolated using the vertex action and the other long edges. -/
theorem vertex_price (d orbit : E) (z : ι → E) (C D δ : ℝ)
    (ho : ‖orbit‖ ≤ C) (hs : ∀ i, ‖z i‖ ≤ D + δ) (h : orbit = d + ∑ i, z i) :
    ‖d‖ ≤ C + (Fintype.card ι : ℝ) * (D + δ) := by
  have eq : d = orbit - ∑ i, z i := by rw [h, add_sub_cancel_right]
  have hz : ‖∑ i, z i‖ ≤ (Fintype.card ι : ℝ) * (D + δ) := by
    have a := sum_le_sum (s:=univ) fun i _ => hs i
    rw [sum_const, card_univ, nsmul_eq_mul] at a
    exact (norm_sum_le _ _).trans a
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add ho hz)

variable [NormedSpace ℝ E]

/-- A change between left and right frames also differentiates a coefficient. -/
theorem multiply_price (d v : E) (a b A B : ℝ) (h : |a| ≤ A) (k : |b| ≤ B) :
    ‖a • d - b • v‖ ≤ A * ‖d‖ + B * ‖v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (mul_le_mul_of_nonneg_right k (norm_nonneg _))

#print axioms Overlap.WeakGraph.finite_frame
#print axioms Overlap.WeakGraph.derivative_price
#print axioms Overlap.WeakGraph.sum_price
#print axioms Overlap.WeakGraph.vertex_price
#print axioms Overlap.WeakGraph.multiply_price

end Overlap.WeakGraph
