-- SPDX-License-Identifier: Apache-2.0
import OctoberPhaseTrains
import YM.Phase.Detect

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open MeasureTheory OS OS.Ground Extraction.Retain
open scoped Topology BigOperators InnerProductSpace
variable {G : Gauge} {L : Register G} {S : Table L} {V : Chamber S timeAxis}
    (P : Spread V) {R : P.Resolution}

/-- Full support converts an inequality on every phase into an exact test
in the scalar moments of the unselected Wilson hierarchy. -/
theorem all_phase_bounds (h : R.Out) (b : P.algebra) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, ‖R.character i b‖ ≤ t) ↔ Tall P b t := by
  constructor
  · intro hb n
    letI : IsProbabilityMeasure R.μ := h.normalized
    have ev (i : R.X) : R.character i ((star b * b)^n) =
        ((‖R.character i b‖^(2*n) : ℝ) : ℂ) := by
      rw [map_pow,map_mul,map_star,pow_mul,Complex.ofReal_pow]
      congr 1
      change starRingEnd ℂ _ * _ = _
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [← h.ground]
    simp_rw [ev,integral_complex_ofReal,Complex.ofReal_re]
    have hi := ((h.weak b).norm.pow (2*n)).integrable_of_hasCompactSupport
      (μ:=R.μ) (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ _ : R.X, t^(2*n) ∂R.μ :=
        integral_mono hi (integrable_const _) fun i =>
          pow_le_pow_left₀ (norm_nonneg _) (hb i) _
      _ = _ := by simp
  · exact fun hm i => bit P h b t ht hm i

/-- If all character values lie in the closed unit disk, its boundary is
attained exactly when all smaller radii are exceeded by a finite even moment. -/
theorem phase_edge [Nonempty R.X] (h : R.Out) (b : P.algebra) (hb : ∀ i, ‖R.character i b‖ ≤ 1) :
    (∃ i, ‖R.character i b‖ = 1) ↔ ∀ t : ℝ, 0 ≤ t → t < 1 → ¬ Tall P b t := by
  constructor
  · rintro ⟨i,hi⟩ t ht hsmall hall
    exact hsmall.not_ge (hi ▸ (all_phase_bounds P h b ht).2 hall i)
  · intro hall
    obtain ⟨i, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (h.weak b).norm.continuousOn
    refine ⟨i, le_antisymm (hb i) ?_⟩
    by_contra! hs
    apply hall _ (norm_nonneg _) hs
    exact (all_phase_bounds P h b (norm_nonneg _)).1 (fun j => hmax (Set.mem_univ j))

end YM.OctoberReview
#print axioms YM.OctoberReview.all_phase_bounds
#print axioms YM.OctoberReview.phase_edge
