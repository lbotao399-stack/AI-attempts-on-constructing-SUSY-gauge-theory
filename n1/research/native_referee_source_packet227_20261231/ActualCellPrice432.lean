import ActualShortResidualRows432
import ActualSelectedExperiment432

/-! Literal original Vacuum(20) is already a bound on the full
observed word minus the signed scalar partition sum. Its price
p_q is the SAME p_q of old Short §1 (1), so with its starting
index 0 the arbitrary epsilon estimate immediately supplies the
uniform fixed-base exponent 2/5. No new RG estimate is asserted. -/
namespace ChargeCalibration
open Filter Topology
open scoped BigOperators
noncomputable section

theorem short_price_at_zero {L : ℝ} (hL : 1<L) (p : ℕ → ℝ)
    (hp : ∀ q, 0 ≤ p q)
    (src : ∀ ε>0, ∃ C>0, ∀ s q, q≤s →
      p s ≤ C*p q*L^(ε*((s-q:ℕ):ℝ))) :
    ∃ C≥0, ∀ q, p q≤C*(L^(2/5:ℝ))^q := by
  obtain ⟨C,hC,H⟩ := src (2/5) (by norm_num)
  refine ⟨C*p 0,by positivity,?_⟩
  intro q
  have h := H q 0 (Nat.zero_le q)
  simp only [Nat.sub_zero] at h
  rw [Real.rpow_mul_natCast (zero_le_one.trans hL.le)] at h
  exact h

/-- This is the original direct full-word estimate, not a new
estimate of the individual four-current signed residual coefficients.
The latter is an optional independent reconstruction. -/
theorem cell_price_from_direct_vacuum (L W C : ℝ) (hL : 1<L)
    (hW : 0≤W) (hC : 0≤C) (p : ℕ → ℝ) (hp : ∀ q, 0≤p q)
    (src : ∀ ε>0, ∃ E>0, ∀ s q, q≤s →
      p s ≤ E*p q*L^(ε*((s-q:ℕ):ℝ)))
    (observed partition : ℕ → CalibrationWord → ℂ)
    (cell20 : ∀ q w, admittedWord w →
      ‖observed q w-partition q w‖≤C*p q*W/decay L q) :
    ∃ P≥0, ∀ q w, admittedWord w →
      ‖observed q w-partition q w‖≤P*(L^(2/5:ℝ))^q*W/decay L q := by
  obtain ⟨E,hE,H⟩ := short_price_at_zero hL p hp src
  refine ⟨C*E,by positivity,?_⟩
  intro q w hw
  have hd : 0≤decay L q := by unfold decay; positivity
  calc
    _ ≤ C*p q*W/decay L q := cell20 q w hw
    _ ≤ C*(E*(L^(2/5:ℝ))^q)*W/decay L q := by
      apply div_le_div_of_nonneg_right _ hd
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H q) hC) hW
    _ = _ := by ring

end
end ChargeCalibration

#print axioms ChargeCalibration.short_price_at_zero
#print axioms ChargeCalibration.cell_price_from_direct_vacuum
