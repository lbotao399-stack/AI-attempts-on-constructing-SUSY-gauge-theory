import Mathlib

/-! The off-diagonal current is detected by the separated divergence test of Short distance (22). Allow errors in both the nominally conserved direction and the total current. Neither current coefficient is divided out. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {s t dS dT : ℂ} {B : ℝ}

theorem divergence_control (hb : 2 ≤ B) (ht : 0 < ‖dT‖)
    (hs : 4*B*‖dS‖ ≤ ‖dT‖)
    (hr : 4*B*‖s*dS+t*dT‖ ≤ (‖s‖+‖t‖)*‖dT‖) :
    B*‖t‖ ≤ ‖s‖ := by
  have p : 0 ≤ 4*B := by linarith
  have h := norm_sub_le (s*dS+t*dT) (s*dS)
  rw [add_sub_cancel_left,norm_mul,norm_mul] at h
  have hn := mul_le_mul_of_nonneg_left h p
  have h1 := mul_le_mul_of_nonneg_left hs (norm_nonneg s)
  have h2 := mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg t) ht.le)
  apply le_of_mul_le_mul_right _ ht
  linarith only [hn,h1,h2,hr,mul_nonneg (norm_nonneg t) ht.le]

theorem mixing_control (hb : 2 ≤ B) (h : B*‖t‖ ≤ ‖s‖) :
    ‖t‖ ≤ ‖s‖ ∧ 4*‖t‖^2 ≤ ‖s‖^2 := by
  have h1 := (mul_le_mul_of_nonneg_right hb (norm_nonneg t)).trans h
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*‖t‖) h1 2
  exact ⟨by linarith [norm_nonneg t], by linarith only [h2]⟩

theorem free_flux_scale :
    -2*(2*Real.pi^2*(1/Real.pi^2))*(-4*Real.pi^2*(1/Real.pi^2)) = (16:ℝ) := by
  field_simp
  ring

#print axioms XuGap.SelectedSector.divergence_control
#print axioms XuGap.SelectedSector.mixing_control
#print axioms XuGap.SelectedSector.free_flux_scale
end XuGap.SelectedSector
