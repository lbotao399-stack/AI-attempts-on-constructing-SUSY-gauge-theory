import ChargeLimit.Bulk.SmallAction

/-! Extract the leading weak-coupling pressure after subtracting exactly the constant term of the article action. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def coefficient (N : ℕ+) (β z : ℝ) :=
  (96*β*count N - Real.log z) / (count N * Real.log β)

lemma sharp (H : Estimates c) (hc : IsCutoff c) (hb : H.threshold ≤ β) (hh : 1 < β)
    (hz : fermionic N β c ≤ z) (hz' : z ≤ bosonic N β c) :
    |coefficient N β z - 72| ≤ H.K / Real.log β + 5 / count N := by
  obtain ⟨ha,hd⟩ := H.bound N hb
  have hp := (Minor.comparison N β hc).1
  have hl := ha.trans (Real.log_le_log hp hz)
  have hu := (Real.log_le_log (hp.trans_le hz) hz').trans hd
  have hx := Vpos N
  have hy := Real.log_pos hh
  unfold bulkTerm at hl hu
  rw [abs_le,coefficient]
  constructor
  · field_simp
    linarith only [hu,hy]
  field_simp
  linarith only [hl,hy]

lemma fraction_limit {L : Ordered.Regulators} (hl : L.Scaling) (H : Estimates L.c) :
    Tendsto (fun n => H.K / Real.log (L.β n) + 5 / count (L.N n)) atTop (𝓝 0) := by
  have hx := (tendsto_const_nhds (x:=H.K)).div_atTop (Real.tendsto_log_atTop.comp hl.coupling)
  have hy := (tendsto_const_nhds (x:=(5:ℝ))).div_atTop (increases hl)
  rw [← add_zero (0:ℝ)]
  exact hx.add hy

end ChargeLimit.Bulk
