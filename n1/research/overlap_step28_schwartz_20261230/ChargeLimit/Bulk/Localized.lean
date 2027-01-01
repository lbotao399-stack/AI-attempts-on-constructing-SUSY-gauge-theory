import ChargeLimit.Bulk.Orbit

/-! Costs of the four coarse and forty-five free links before restoring the gauge orbit volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

def cube (β : ℝ) (c : SU2 → ℝ) (r : ℝ) (N : ℕ+) :=
  ∫ V, localized β c r V ∂law (Edge N)

lemma initial (D : Scale) (S : Sampling) (B : FiberBound c) (W : LocalHaar.Window)
    (hc : IsCutoff c) (N : ℕ+) (hb : 0 ≤ β) (hr : 0 < r) (hu : β*r^2 ≤ 1)
    (ht : r ≤ B.radius) (hs : r ≤ S.radius) (hr' : r ≤ 1)
    (ha : r ≤ W.a) (hd : r ≤ W.d/2) :
    fieldFactor N β *
      (B.value * S.a * (chartFactor W * D.a^3)^4 / (2*S.k) * r^147)^count N ≤
        cube β c r N := by
  have he := factor_pos N β
  have hp := B.good
  have hq := S.good
  have hz := D.pos
  have hk := S.steps
  have hh := local_average (local_cont β r hc) (local_nn _ _ hc)
    (fun _ => local_supp hr hd) (show 0 ≤ D.a*r by positivity)
    ((mul_le_of_le_one_left hr.le D.small).trans ha) (by positivity)
    (grid_local (N:=N) D S B hc hb hr hu ht hs hr')
  rw [edge_count,pow_mul] at hh
  have hi : 0 ≤ cube β c r N := integral_nonneg (local_nn _ _ hc)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*S.k:ℝ)^count N)
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_right (power_count (count_pos N)) hi))
  rw [mul_left_comm,← mul_pow,div_mul_eq_mul_div, mul_div_cancel₀ _ (by positivity : (2*S.k:ℝ) ≠ 0)]
  exact le_of_eq (by ring)

end ChargeLimit.Bulk
