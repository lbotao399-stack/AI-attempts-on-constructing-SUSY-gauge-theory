import OrderedMass.Lower

/-! Center the undivided insertion before taking its absolute angular mean. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}
variable {χ : ℂ → ℂ}

def weighted (χ q : ℂ → ℂ) (s : ℂ) : ℂ := χ s * q s

def defect (χ p q : ℂ → ℂ) (s : ℂ) : ℂ :=
  χ s * (p s - p 0 / q 0 * q s)

structure Envelope (R A B : ℝ) (χ p q : ℂ → ℂ) : Prop where
  normal : weighted χ q 0 = 1
  vacuum : Cap R B (weighted χ q)
  insertion : Cap R A (defect χ p q)

theorem Envelope.source (h : Envelope R A B χ p q) : q 0 ≠ 0 := by
  have hn : χ 0 * q 0 = 1 := h.normal
  exact (mul_ne_zero_iff.mp (hn.trans_ne one_ne_zero)).2

theorem Envelope.centered (h : Envelope R A B χ p q) : defect χ p q 0 = 0 := by
  simp only [defect, div_mul_cancel₀ _ h.source, sub_self, mul_zero]

theorem Envelope.no_zeros (h : Envelope R A B χ p q) (hw : ‖w‖ < R)
    (hB : 2 * ‖w‖ * B ≤ R - ‖w‖) : χ w ≠ 0 ∧ q w ≠ 0 := by
  have hh := h.vacuum.lower h.normal hw hB
  exact mul_ne_zero_iff.mp <| norm_pos_iff.mp <| lt_of_lt_of_le (by norm_num) hh

theorem unweight (hh : 1 / 2 ≤ ‖weighted χ q w‖) :
    ‖p w / q w - p 0 / q 0‖ ≤ 2 * ‖defect χ p q w‖ := by
  have hn : χ w * q w ≠ 0 := norm_pos_iff.mp <| lt_of_lt_of_le (by norm_num) hh
  obtain ⟨hx,hq⟩ := mul_ne_zero_iff.mp hn
  have e : p w / q w - p 0 / q 0 = defect χ p q w / weighted χ q w := by
    unfold defect weighted
    rw [mul_div_mul_left _ _ hx, sub_div, mul_div_cancel_right₀ _ hq]
  rw [e, norm_div, div_le_iff₀ (show 0 < ‖weighted χ q w‖ from norm_pos_iff.mpr hn)]
  nlinarith [norm_nonneg (defect χ p q w)]

theorem Envelope.ratio (h : Envelope R A B χ p q) (hw : ‖w‖ < R)
    (hB : 2 * ‖w‖ * B ≤ R - ‖w‖) :
    ‖p w / q w - p 0 / q 0‖ ≤ 2 * (‖w‖ / (R - ‖w‖) * A) := by
  refine (unweight (h.vacuum.lower h.normal hw hB)).trans ?_
  simpa only [h.centered, sub_zero] using
    mul_le_mul_of_nonneg_left (h.insertion.difference hw) (show (0:ℝ) ≤ 2 from by norm_num)

theorem Envelope.step (h : Envelope R A B χ p q) (hR : 2 ≤ R) (hB : 4 * B ≤ R) :
    ‖p 1 / q 1 - p 0 / q 0‖ ≤ 4 * (A / R) := by
  refine (unweight (h.vacuum.at_one h.normal hR hB)).trans ?_
  have h₁ := h.insertion.slope hR
  rw [h.centered, sub_zero] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

#print axioms OrderedMass.weighted
#print axioms OrderedMass.defect
#print axioms OrderedMass.Envelope
#print axioms OrderedMass.Envelope.source
#print axioms OrderedMass.Envelope.centered
#print axioms OrderedMass.Envelope.no_zeros
#print axioms OrderedMass.unweight
#print axioms OrderedMass.Envelope.ratio
#print axioms OrderedMass.Envelope.step

end OrderedMass
end
