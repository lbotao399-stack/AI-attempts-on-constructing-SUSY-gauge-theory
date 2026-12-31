import ChargeCalibration.Adaptive

namespace ChargeCalibration

variable {W W' : ℝ}

theorem enlarge_term {x : ℂ} {P : ℝ} (h : ‖x‖ ≤ P * W)
    (hw : 0 < W) (hl : W ≤ W') : ‖x‖ ≤ P * W' := by
  have hp : 0 ≤ P := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans h) hw
  exact h.trans (mul_le_mul_of_nonneg_left hl hp)

theorem enlarge_row {x y : ℂ} {u L C₀ ε : ℝ} {q : ℕ}
    (h : Resolved x y u L q W C₀ ε) (hw : 0 < W) (hl : W ≤ W') :
    Resolved x y u L q W' C₀ ε := by
  obtain ⟨z, hx, hy, he⟩ := h
  refine ⟨z, hx, hy, ?_, he.free, he.growth, he.tail⟩
  intro j
  rw [mul_div_right_comm]
  exact enlarge_term (by rw [div_mul_eq_mul_div]; exact he.cell j) hw hl

theorem enlarge_panel {p : Frame} {v : Readings} {b : Free} {L C₀ ε : ℝ} {q : ℕ}
    (h : Panel p v b L q W C₀ ε) (hw : 0 < W) (hl : W ≤ W') :
    Panel p v b L q W' C₀ ε :=
  ⟨enlarge_row h.S hw hl, enlarge_row h.T hw hl, enlarge_row h.Z hw hl,
    enlarge_row h.SS hw hl, enlarge_row h.ST hw hl, enlarge_row h.TS hw hl,
    enlarge_row h.TT hw hl⟩

/-- Enlarge only the weight. Every level, reading and transport is retained. -/
theorem enlarge_experiment {d : Cell} {a m : ℝ} (E : Experiment d W a m)
    (hw : 0 < W) (hl : W ≤ W') : Nonempty (Experiment d W' a m) := by
  obtain ⟨n, c, x, D, h, he, hc⟩ := E.mass
  exact ⟨E.chain, E.raw, ⟨n, c, x, D, h, fun j => enlarge_term (he j) hw hl, hc⟩,
    E.ward, fun q hq => enlarge_panel (E.words q hq) hw hl⟩

theorem weight_mono {M M' t A : ℝ} (h : M ≤ M') (ha : 0 ≤ A) :
    weight (M + t) M A ≤ weight (M' + t) M' A :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ha)

end ChargeCalibration

#print axioms ChargeCalibration.enlarge_term
#print axioms ChargeCalibration.enlarge_row
#print axioms ChargeCalibration.enlarge_panel
#print axioms ChargeCalibration.enlarge_experiment
#print axioms ChargeCalibration.weight_mono
