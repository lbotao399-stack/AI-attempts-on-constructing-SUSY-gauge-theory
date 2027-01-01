import ChargeLimit.Bulk.Fits

/-! Vacuum fraction of the restricted region. The original denominator is positive and the retained fraction tends to one. -/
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

def share (H : Estimates c) (N : ℕ+) (β q : ℝ) :=
  (∫ U in (outside H N β q)ᶜ, Contact.density β c U ∂gaugeMeasure (N*2)) / fermionic N β c

lemma share_bounds (H : Estimates c) (hc : IsCutoff c) (N : ℕ+) (hb : 2*H.threshold ≤ β) (q : ℝ) :
    1 - Real.exp (-q) ≤ share H N β q ∧ share H N β q ≤ 1 := by
  have hp := (Minor.comparison N β hc).1
  have he :
      (∫ U in outside H N β q, Contact.density β c U ∂gaugeMeasure (N*2)) / fermionic N β c +
      share H N β q = 1 := by
    rw [share,← add_div,integral_add_compl (measurable_outside _ _ _ _)
      (Contact.density_integrable _ _ hc)]
    exact div_self hp.ne'
  have ht := vacuum_tail H N hc hb q
  have hh : 0 ≤ (∫ U in outside H N β q, Contact.density β c U ∂gaugeMeasure (N*2)) /
      fermionic N β c :=
    div_nonneg (integral_nonneg (Contact.density_nonneg hc)) hp.le
  constructor <;> linarith only [he,hh,ht]

theorem fraction (hl : L.Scaling) (H : Estimates L.c) (hw : Fits L w) :
    Tendsto (fun n => share H (L.N n) (L.β n) (w n)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp hw.grows))
  rw [sub_zero] at ht
  have hb := hl.coupling.eventually (eventually_ge_atTop (2*H.threshold))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (hb.mono fun n hn => (share_bounds H hl.cutoff _ hn _).1)
    (hb.mono fun n hn => (share_bounds H hl.cutoff _ hn _).2)

end ChargeLimit.Bulk
