import ChargeCalibration.Cell

namespace ChargeCalibration

variable {d : Cell} {W a m : ℝ} {q₀ q : ℕ} (E : Experiment d W a m)

theorem level_comparison (hw : 0 ≤ W) (h : d.s < q) :
    Compared (rescale (E.chain.frame q) (E.raw q)) (freeValues d.b) (error d W q) :=
  panel_error (E.words q h) (ratio_pos d.k) hw

/-- The source inequality for the adaptive lemma at each admissible q. -/
theorem level_lower (E : Experiment d W a m) (hw : 0 ≤ W) (h : d.s < q)
    (he : error d W q ≤ threshold d.b) :
    lower d.k d.b / (d.k.R^q)^d.k.ν ≤ a :=
  calibrated_lower E.chain q (E.ward q h) (level_comparison E hw h) he

/-- (21) on one and the same selected level, including its upper cost.
The quantifier over the experiment is after the choice of q. -/
theorem finite_scale (hq₀ : Ready d q₀) (hw : 1 ≤ W) :
    ∃ q ≥ q₀, d.k.R^q ≤ overhead d q₀ * W ∧
      ∀ {a m : ℝ} (E : Experiment d W a m),
        1/2 ≤ ‖(E.chain.dir q).σ‖ ∧
        d.b.c * physicalScale (E.chain.frame q) (E.chain.dir q) / 2 ≤ a ∧
        a ≤ 3 * (d.b.c * physicalScale (E.chain.frame q) (E.chain.dir q)) / 2 ∧
        lower d.k d.b / (d.k.R^q)^d.k.ν ≤ a := by
  obtain ⟨q, hq, he, hr⟩ := select_level hq₀ hw
  refine ⟨q, hq, hr, ?_⟩
  intro a m F
  have hs := hq₀.1.trans_le hq
  have hw' := zero_le_one.trans hw
  have h := calibrate (F.ward q hs) (level_comparison F hw' hs) he
  exact ⟨h.1, h.2.1, h.2.2.1, level_lower F hw' hs he⟩

theorem weighted_lower (E : Experiment d W a m) (hq₀ : Ready d q₀) (hw : 1 ≤ W) :
    lower d.k d.b / (overhead d q₀ * W)^d.k.ν ≤ a := by
  obtain ⟨q, _, hq, hs⟩ := finite_scale hq₀ hw
  have hr := pow_pos (zero_lt_one.trans (base_gt d.k)) q
  exact (div_le_div_of_nonneg_left (lower_pos d.k d.b).le (Real.rpow_pos_of_pos hr _)
    (Real.rpow_le_rpow hr.le hq d.k.hν.le)).trans (hs E).2.2.2

theorem action_pos (E : Experiment d W a m) (hw : 1 ≤ W) : 0 < a := by
  obtain ⟨q₀, hq₀⟩ := cutoff_exists d
  have h := Real.rpow_pos_of_pos (mul_pos (overhead_pos d q₀) (zero_lt_one.trans_le hw)) d.k.ν
  exact (div_pos (lower_pos d.k d.b) h).trans_le (weighted_lower E hq₀ hw)

end ChargeCalibration

#print axioms ChargeCalibration.level_comparison
#print axioms ChargeCalibration.level_lower
#print axioms ChargeCalibration.finite_scale
#print axioms ChargeCalibration.weighted_lower
#print axioms ChargeCalibration.action_pos
