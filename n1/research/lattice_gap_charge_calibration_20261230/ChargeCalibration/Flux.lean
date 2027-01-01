import ChargeCalibration.Mixing

namespace ChargeCalibration
open scoped ComplexConjugate

/-- The reflected current is first. The four ordered terms are retained. -/
noncomputable def flux (w : Direction) (v : Readings) : ℂ :=
  conj w.σ * w.σ * v.SS + conj w.σ * w.τ * v.ST +
  conj w.τ * w.σ * v.TS + conj w.τ * w.τ * v.TT

variable {w : Direction} {v : Readings} {B δ : ℝ}

theorem separate_leading (w : Direction) (v : Readings) :
    flux w v - (↑(‖w.σ‖^2) : ℂ) * v.Z =
      conj w.σ * w.σ * (v.SS - v.Z) + conj w.σ * w.τ * v.ST +
      conj w.τ * w.σ * v.TS + conj w.τ * w.τ * v.TT := by
  unfold flux
  rw [Complex.ofReal_pow, Complex.conj_mul']
  ring

theorem four_terms (w : Direction) (hc : Close v B δ) :
    ‖flux w v - (↑(‖w.σ‖^2) : ℂ) * v.Z‖ ≤
      ‖w.σ‖ * ‖w.σ‖ * (2 * δ) + ‖w.σ‖ * ‖w.τ‖ * B +
      ‖w.τ‖ * ‖w.σ‖ * B + ‖w.τ‖ * ‖w.τ‖ * B := by
  have hz : ‖v.SS - v.Z‖ ≤ 2 * δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub v.SS 1 v.Z
    rw [norm_sub_rev 1] at h
    linarith [hc.SS, hc.Z]
  rw [separate_leading]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      simp only [norm_mul, Complex.norm_conj]
      exact add_le_add (mul_le_mul_of_nonneg_left hz (by positivity))
        (mul_le_mul_of_nonneg_left hc.ST (by positivity))
    · simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hc.TS (by positivity)
  · simp only [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hc.TT (by positivity)

theorem mixing_budget {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) (hB : 1 ≤ B)
    (hd : 0 ≤ δ) (hsmall : δ ≤ 1/2) (ht : z ≤ 2 * δ * u) :
    u * u * (2 * δ) + u * z * B + z * u * B + z * z * B ≤
      10 * B * δ * u^2 := by
  have hb : 0 ≤ B := by linarith
  calc
    _ ≤ u * u * (2 * δ) + u * (2 * δ * u) * B +
        (2 * δ * u) * u * B + (2 * δ * u) * (2 * δ * u) * B := by gcongr
    _ = (2 + 4 * B + 4 * δ * B) * δ * u^2 := by ring
    _ ≤ _ := by
      have hl : 2 + 4 * B + 4 * δ * B ≤ 10 * B := by nlinarith
      gcongr

theorem flux_error (h : Conserved w v) (hc : Close v B δ) (hB : 1 ≤ B) (hd : δ ≤ 1/2) :
    ‖flux w v - (↑(‖w.σ‖^2) : ℂ) * v.Z‖ ≤ 10 * B * δ * ‖w.σ‖^2 :=
  (four_terms w hc).trans (mixing_budget (norm_nonneg _) (norm_nonneg _) hB
    ((norm_nonneg _).trans hc.S) hd (transverse h hc hd))

end ChargeCalibration

#print axioms ChargeCalibration.separate_leading
#print axioms ChargeCalibration.four_terms
#print axioms ChargeCalibration.mixing_budget
#print axioms ChargeCalibration.flux_error
