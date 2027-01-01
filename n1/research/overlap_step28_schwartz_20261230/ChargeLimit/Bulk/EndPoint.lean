import ChargeLimit.Bulk.Intensive

/-! No relative rate between the continuum, thermodynamic and cold limits is needed for the two pressure coefficients. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}
variable {w : ℕ → ℝ}

lemma leading (hl : L.Scaling) (z : ℕ → ℝ)
    (hz : ∀ n, fermionic (L.N n) (L.β n) L.c ≤ z n ∧ z n ≤ bosonic (L.N n) (L.β n) L.c) :
    Tendsto (fun n => coefficient (L.N n) (L.β n) (z n)) atTop (𝓝 72) := by
  obtain ⟨H⟩ := pressure hl.cutoff
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (fraction_limit hl H)
  filter_upwards [hl.coupling.eventually (eventually_ge_atTop H.threshold),
    hl.coupling.eventually (eventually_gt_atTop 1)] with n hn hh
  rw [Real.norm_eq_abs]
  exact sharp H hl.cutoff hn hh (hz n).1 (hz n).2

theorem pressures (hl : L.Scaling) :
    Tendsto (fun n => coefficient (L.N n) (L.β n) (fermionic (L.N n) (L.β n) L.c))
      atTop (𝓝 72) ∧
    Tendsto (fun n => coefficient (L.N n) (L.β n) (bosonic (L.N n) (L.β n) L.c))
      atTop (𝓝 72) :=
  ⟨leading hl _ (fun _ => ⟨le_rfl,(Minor.comparison _ _ hl.cutoff).2⟩),
    leading hl _ (fun _ => ⟨(Minor.comparison _ _ hl.cutoff).2,le_rfl⟩)⟩

end ChargeLimit.Bulk
