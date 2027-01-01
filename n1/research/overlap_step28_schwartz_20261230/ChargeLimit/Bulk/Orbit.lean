import ChargeLimit.Bulk.Local

/-! Summation before integration permits exact zeroes of the physical operator between or at grid points. -/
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

lemma grid_local (D : Scale) (S : Sampling) (B : FiberBound c)
    (hc : IsCutoff c) (hb : 0 ≤ β) (hr : 0 < r) (hu : β*r^2 ≤ 1)
    (ht : r ≤ B.radius) (hs : r ≤ S.radius) (hr' : r ≤ 1)
    (X : Space (Edge N)) (hx : ‖X‖ ≤ D.a*r) :
    fieldFactor N β * (B.value * r^135)^count N * S.a^count N ≤
      ∑ j ∈ Finset.range (S.k * count N),
        localized β c r (put (sample (S.k * count N) j • X)) := by
  have ha := (angles_norm X).trans (hx.trans
    ((mul_le_of_le_one_left hr.le D.small).trans hs))
  have he := factor_pos N β
  have hp := B.good
  refine (mul_le_mul_of_nonneg_left (S.lower ha) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← scale_angles]
  have h := Finset.mem_range.mp hj
  exact local_bound B hc hb hr hu ht (D.segment hr' hx
    ((abs_of_pos (sample_pos h)).le.trans (sample_bounds h).2))

lemma edge_count (N : ℕ+) : Fintype.card (Edge N) = 4 * count N := by
  simp only [Edge,Fintype.card_prod,TreeHaar.card_sites,Fintype.card_fin,count,mul_comm]

lemma power_count {n : ℕ} (hn : 0 < n) {k : ℕ} :
    (↑(k*n) : ℝ) ≤ (2*k:ℝ)^n := by
  have hx : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have hy : k ≤ k^n := Nat.le_self_pow hn.ne' _
  rw [mul_pow,mul_comm]
  exact_mod_cast Nat.mul_le_mul hx hy

end ChargeLimit.Bulk
