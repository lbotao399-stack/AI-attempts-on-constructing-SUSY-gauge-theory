import ChargeCalibration.Calibration
import ChargeCalibration.SmearedPair
import ChargeCalibration.SmearedCurrent

namespace ChargeCalibration
open MeasureTheory

theorem testT_ne (p : Separation) {κ κ' : ℝ} (h : 0 < κ) (h' : 0 < κ') :
    testT p κ κ' ≠ 0 := by
  letI := p.finite
  have hm : 0 < p.law.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr p.mass) (measure_ne_top _ _)
  have hr := p.hr
  have hn : 0 < -(testT p κ κ').re :=
    lt_of_lt_of_le (by positivity) (testT_floor p h h')
  intro he
  simp [he] at hn

/-- Coefficient after the two one-letter fluxes of Physical charges (3). -/
noncomputable def c₀ (κ κ' : ℝ) :=
  -2 * (2 * Real.pi^2 * κ) * (-4 * Real.pi^2 * κ')

theorem flux_constant (κ κ' : ℝ) :
    c₀ κ κ' = 16 * Real.pi^4 * κ * κ' := by unfold c₀; ring

theorem physical_constant : c₀ (1 / Real.pi^2) (1 / Real.pi^2) = 16 := by
  rw [flux_constant]
  have h := Real.pi_pos
  field_simp
  ring

/-- A simultaneous free reference for the seven comparisons. Only
the three mixed amplitudes are unspecified. -/
noncomputable def reference (p : Separation) (st ts tt : ℂ) : Free where
  T := testT p (1 / Real.pi^2) (1 / Real.pi^2)
  Z := testZ p (1 / Real.pi^2)
  c := c₀ (1 / Real.pi^2) (1 / Real.pi^2)
  ST := st
  TS := ts
  TT := tt
  hT := testT_ne _ (by positivity) (by positivity)
  hZ := testZ_ne _ (by positivity)
  hc := by rw [physical_constant]; norm_num

theorem physical_calibration (p : Separation) (st ts tt : ℂ)
    {k : Frame} {v : Readings} {w : Direction} {a d : ℝ}
    (h : Ward k v w a) (hc : Compared (rescale k v) (freeValues (reference p st ts tt)) d)
    (hs : d ≤ threshold (reference p st ts tt)) :
    1/2 ≤ ‖w.σ‖ ∧ 8 * physicalScale k w ≤ a ∧ a ≤ 24 * physicalScale k w ∧
      4 * gain k ≤ a := by
  obtain ⟨hu, hlo, hhi, hg⟩ := calibrate h hc hs
  have he : (reference p st ts tt).c = 16 := physical_constant
  rw [he] at hlo hhi hg
  exact ⟨hu, by linarith, by linarith, by linarith⟩

end ChargeCalibration

#print axioms ChargeCalibration.testT_ne
#print axioms ChargeCalibration.flux_constant
#print axioms ChargeCalibration.physical_constant
#print axioms ChargeCalibration.physical_calibration
