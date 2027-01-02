import CoreStar
import MeshFrost

/-! # Uniform comparison on all the native Month schedules -/
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open YM.CF.Paige YM.CF.Vale.Grace YM.CF.Skye YM.CF.Scree YM.CF.Spire YM.CF.Peaks
open Filter ConnectedCutoff
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {B : Side} {U : Grasp V.U B δ}

/-- The error sequence is independent of the period, exterior links,
choice of schedule and matched inverse coupling at each depth. -/
theorem starRatio_month_at_shift (W : GivenX V U) {w : SU2 → ℝ} (hw : IsCutoff w)
    {x : ℝ} (hx : 0 ≤ x) {d : ℝ} (hd : matchedShift w d) :
    ∃ (E : ℕ → ℝ), Summable E ∧ ∀ᶠ j : ℕ in atTop,
      ∀ (n : ℕ) (T : Month x 1 6 2 n V W) (b : ℝ), matchedX (hat R.L x j) b →
      ∀ {N : ℕ+} (y : Lattice N) (A : GaugeField (N*2)),
        |starRatio (b-d) w y A -
          starRatio 0 (actionCutoff (T.a j).threshold b (flowAction K.top.clip)) y A| ≤ E j := by
  have hc : 0 < billX R.L := mul_pos (Gauge.slopeConstant_pos yet_one)
    (Real.log_pos (by exact_mod_cast (show 1 < R.L.val from lt_of_lt_of_le (by decide) R.coarse)))
  have he : ∀ᶠ j : ℕ in atTop, billX R.L * j ≤ hat R.L x j :=
    Eventually.of_forall fun j => by rw [mul_comm]; exact le_add_of_nonneg_left hx
  have ht := tendsto_atTop_mono' atTop he (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  obtain ⟨C,_,h⟩ := starRatio_matched_at_shift K.top.clip hw hd
  refine ⟨_,(scale_sixth_summable hc he).mul_left C,?_⟩
  filter_upwards [ht.eventually h] with j hj
  intro n T b hb N y A
  rw [(T.boot j).1,hidden_temp (hx.trans (crown R.L x j))]
  exact hj b hb.1 hb.2 y A

theorem starRatio_month (W : GivenX V U) {w : SU2 → ℝ} (hw : IsCutoff w)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ (d : ℝ) (E : ℕ → ℝ), Summable E ∧ ∀ᶠ j : ℕ in atTop,
      ∀ (n : ℕ) (T : Month x 1 6 2 n V W) (b : ℝ), matchedX (hat R.L x j) b →
      ∀ {N : ℕ+} (y : Lattice N) (A : GaugeField (N*2)),
        |starRatio (b-d) w y A -
          starRatio 0 (actionCutoff (T.a j).threshold b (flowAction K.top.clip)) y A| ≤ E j := by
  obtain ⟨d,hd⟩ := core_log_shift hw
  exact ⟨d,starRatio_month_at_shift W hw hx hd⟩

end
end Paper.Occupied
