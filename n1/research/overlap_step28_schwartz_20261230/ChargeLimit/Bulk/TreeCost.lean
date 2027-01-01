import ChargeLimit.Bulk.TreeLaw

/-! Bound the localized bump by a product on the full coarse spanning tree. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

lemma one_cost (hb : 0 < β) (hu : β*r^2 = 1) {g : SU2} (hg : chord g < 2*r) :
    1 ≤ Real.exp 2 * Gibbs.kernel (β/2) g := by
  rw [Gibbs.kernel,← Real.exp_add,Real.one_le_exp_iff]
  have hj := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Forest.su.nonneg g) hg.le 2) hb.le
  linarith only [hj,hu]

lemma tree_cost (hb : 0 < β) (hr : 0 < r) (hu : β*r^2 = 1)
    (V : GaugeField N) (g : Links (Lattice N)) :
    bump (2*r) (gaugeTransform g V) ≤
      Real.exp 2 ^ (vertices N).card *
        ∏ x ∈ vertices N, Gibbs.kernel (β/2) (turn V x g) := by
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  by_cases h : bump (2*r) (gaugeTransform g V) = 0
  · rw [h]
    exact Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have ht : 0 < 2*r := by positivity
  have hx := (dist_pi_lt_iff ht).mp (supported ht h)
  refine (bump_le _ _).trans (Finset.one_le_prod fun x _ => one_cost hb hu ?_)
  have he := hx (x,dir x)
  change dist (turn V x g).val (1:Tree.Mat) < 2*r at he
  rwa [dist_eq_norm] at he

end ChargeLimit.Bulk
