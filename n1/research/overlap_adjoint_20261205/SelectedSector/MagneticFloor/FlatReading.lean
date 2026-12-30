import SelectedSector.FlatSum

/-! Only a scalar reading at held links. Use the same
sampled band and every ordered entry of the original word series.
The connected rows, logarithmic scalar and interaction may vary
with cutoff and held configuration. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open MagneticGrid
open ActualFiniteSU2OverlapU01 (Config linkMeasure)
variable {S : MagneticScales} [NeZero S.n] {C a r W w e : ℝ} {V : Config S.n}
    {h : VacuumTime S C a r W} {t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}

structure FlatReading (h : VacuumTime S C a r W)
    (t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (w e : ℝ) where
  width : ℕ
  rows : ConnectedRows S.n C a
  regular : WordSum S.n
  price : wordCost (vacuumRadius (h.band t width rows) vacuumD) regular ≤ w
  exponent : ℝ
  lower : e ≤ exponent

variable (f : FlatReading h t w e)

def FlatReading.reads (v : ℝ) : Prop :=
  ∀ m, ∀ Z : Reading (h.band t f.width f.rows) m, Ordered Z →
    Tendsto (fun l => Real.exp f.exponent * (vacuumPart Z f.regular l).re) atTop (𝓝 v)

theorem FlatReading.lower_bound (hw : w < Real.log 2) {v : ℝ} (hv : f.reads v) :
    Real.exp e * (flatVolume S.n * (2-Real.exp w)) ≤ v := by
  obtain ⟨m,Z,⟨o⟩⟩ := vacuum_order h t f.width f.rows
  have p : 0 < 2-Real.exp w := sub_pos.mpr
    ((Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)).mp hw)
  refine ge_of_tendsto (hv m Z o) (Eventually.of_forall fun l => ?_)
  exact mul_le_mul (Real.exp_le_exp.mpr f.lower)
    (flat_floor (vacuum_chart h t f.width f.rows) o l f.price hw)
    (mul_nonneg (flat_volume_pos _).le p.le) (Real.exp_pos _).le

theorem from_unmarked {v : ℝ} (z : Unmarked h t v) :
    ∃ f : FlatReading h t (1/4) (-S.C*(1+S.x)*(S.n:ℝ)^4), f.reads v :=
  ⟨⟨z.width,z.rows,z.regular,z.price.trans h.small,z.exponent,z.lower⟩,z.original⟩

#print axioms XuGap.SelectedSector.FlatReading
#print axioms XuGap.SelectedSector.FlatReading.reads
#print axioms XuGap.SelectedSector.FlatReading.lower_bound
#print axioms XuGap.SelectedSector.from_unmarked
end XuGap.SelectedSector
