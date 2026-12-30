import PairedWords.Recorded

/-! Remove a common positive compensator using only a lower bound for the compensated physical vacuum. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {I : Type} {M B c ε : ℝ} {x Z : ℂ} {A T : Matrix I I ℂ}

def compensate (c : ℝ) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => (c : ℂ) * A i j

theorem remove_scale (hc : 0 < c) (hv : 1 ≤ M * (c * ‖Z‖))
    (hb : 0 ≤ B) (h : ‖(c:ℂ) * x‖ ≤ B) : ‖x‖ ≤ B * M * ‖Z‖ := by
  apply le_of_mul_le_mul_left _ hc
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le] at h
  calc
    _ ≤ B := h
    _ ≤ B * (M * (c * ‖Z‖)) := le_mul_of_one_le_right hb hv
    _ = _ := by ring

def majorant (M : ℝ) := (M+2) * M^2 * M

theorem Recorded.auxiliary (h : Recorded (compensate c A) (compensate c T) M ε)
    (hc : 0 < c) (hv : 1 ≤ M * (c * ‖Z‖)) (x y : I) :
    ‖T x y‖ ≤ M^2 * M * ‖Z‖ :=
  remove_scale hc hv (sq_nonneg _) (h.estimate x y).right

theorem Recorded.error (h : Recorded (compensate c A) (compensate c T) M ε)
    (hM : 0 ≤ M) (he : 0 ≤ ε) (hc : 0 < c) (hv : 1 ≤ M * (c * ‖Z‖)) (x y : I) :
    ‖A x y - T x y‖ ≤ majorant M * ε * ‖Z‖ := by
  have hx := (h.estimate x y).bound
  rw [compensate,compensate,← mul_sub] at hx
  refine (remove_scale hc hv (by positivity) hx).trans (le_of_eq ?_)
  unfold majorant
  ring

#print axioms PairedWords.compensate
#print axioms PairedWords.remove_scale
#print axioms PairedWords.majorant
#print axioms PairedWords.Recorded.auxiliary
#print axioms PairedWords.Recorded.error

end PairedWords
end
