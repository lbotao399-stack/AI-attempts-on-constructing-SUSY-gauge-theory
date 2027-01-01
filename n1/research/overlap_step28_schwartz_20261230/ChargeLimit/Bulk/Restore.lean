import ChargeLimit.Bulk.TreeCost

/-! Exactly one independent Gaussian factor per coarse site except the root. The signed vacuum retains its original normalization. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

def orbitCost (N : ℕ+) (β : ℝ) :=
  (Real.exp 2 * Gibbs.gaussian (β/2)) ^ (vertices N).card

lemma orbit_cost (hb : 0 < β) (hr : 0 < r) (hu : β*r^2 = 1) (V : GaugeField N) :
    overlap r V ≤ orbitCost N β := by
  have hh : Continuous (fun g : Links (Lattice N) => gaugeTransform g V) := by
    unfold gaugeTransform
    fun_prop
  have ht := continuous_finsetProd (vertices N)
    (fun x _ => (kernel_cont (β/2)).comp (turn_cont V x))
  rw [orbitCost,mul_pow,← tree_law V,← integral_const_mul]
  exact integral_mono
    (((bump_cont (Edge N) (2*r)).comp hh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (tree_cost hb hr hu V)

lemma restore (N : ℕ+) (hc : IsCutoff c) (hb : 0 < β) (hr : 0 < r) (hu : β*r^2 = 1) :
    cube β c r N ≤ orbitCost N β * Minor.fermionic N β c := by
  rw [average N β r hc,← marginal_vacuum N β hc,← integral_const_mul]
  have he := marginal (N:=N) β hc
  refine integral_mono (((overlap_cont r N).mul he).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((continuous_const.mul he).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun V => ?_
  exact mul_le_mul_of_nonneg_right (orbit_cost hb hr hu V) (Thermal.Signed.density_nn _ hc _)

end ChargeLimit.Bulk
