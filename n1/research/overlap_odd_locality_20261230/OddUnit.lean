import OddTaper
import GoT.Lib.Band

/-!
# Unit cutoff and vanishing under all positive error bounds
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Filter Topology

theorem unit_cut : ∃ χ : Test, HasCompactSupport χ ∧ ∀ x, ‖x‖ ≤ 1 → χ x = 1 := by
  obtain ⟨χ,k,_,e,_⟩ := Band.exists_cutoff (isCompact_closedBall (0 : E4) 1) isOpen_univ
    (Set.subset_univ _)
  refine ⟨χ,k,fun x hx => ?_⟩
  have b : x ∈ Metric.closedBall (0 : E4) 1 := by simpa using hx
  exact (e.filter_mono (nhds_le_nhdsSet b)).self_of_nhds

theorem vanish (z : ℂ) {K : ℝ} (n : 0 ≤ K)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → ‖z‖ ≤ a * K) : z = 0 := by
  by_contra nz
  have q := norm_pos_iff.mpr nz
  let a := min 1 (‖z‖ / (K+1))
  have p : 0 < a := by unfold a; positivity
  have u : a * (K+1) ≤ ‖z‖ := (le_div_iff₀ (by positivity : 0 < K+1)).mp (min_le_right _ _)
  have v := h a p (min_le_left _ _)
  linarith

#print axioms OddLocal.unit_cut
#print axioms OddLocal.vanish
end OddLocal
