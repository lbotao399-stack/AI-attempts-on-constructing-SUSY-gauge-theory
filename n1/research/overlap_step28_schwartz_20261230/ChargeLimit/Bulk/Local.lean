import ChargeLimit.Bulk.Angles

/-! Use one compactly supported function of the entire coarse field, retaining the physical vacuum weight. -/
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

def localized (β : ℝ) (c : SU2 → ℝ) (r : ℝ) (V : GaugeField N) :=
  bump (2*r) V * Thermal.Signed.density β c V

lemma local_cont (β r : ℝ) (hc : IsCutoff c) :
    Continuous (localized (N:=N) β c r) :=
  (bump_cont _ _).mul (marginal β hc)

lemma local_nn (β r : ℝ) (hc : IsCutoff c) (V : GaugeField N) : 0 ≤ localized β c r V :=
  mul_nonneg (bump_nn _ _) (Thermal.Signed.density_nn _ hc _)

lemma local_supp (hr : 0 < r) (ht : r ≤ W.d/2) (h : localized β c r V ≠ 0) :
    dist V 1 ≤ W.d :=
  (supported (by positivity : 0 < 2*r) (left_ne_zero_of_mul h)).le.trans (by linarith)

lemma local_bound (D : FiberBound c) (hc : IsCutoff c) (hb : 0 ≤ β) (hr : 0 < r)
    (hu : β*r^2 ≤ 1) (ht : r ≤ D.radius) (hv : ∀ e, chord (V e) ≤ r) :
    fieldFactor N β * (D.value * r^135)^count N * pf V ≤ localized β c r V := by
  have hd : dist V 1 ≤ r := by
    refine (dist_pi_le_iff hr.le).mpr fun e => ?_
    change dist (V e).val (1:Tree.Mat) ≤ r
    rw [dist_eq_norm]
    exact hv e
  rcases le_total 0 (pf V) with hp|hp
  · rw [localized,full (by positivity : 0 < 2*r) (show dist V 1 ≤ 2*r/2 by linarith),one_mul]
    exact mul_le_mul_of_nonneg_right (D.lower hb hr hu ht hv) hp
  have hf := factor_pos N β
  have he := D.good
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp).trans (local_nn _ _ hc _)

end ChargeLimit.Bulk
