import SelectedSector.MixedFlux

/-! A quantitative one-probe version of the calibration in Vacuum energy (21). For s=Λσ and t=Λτ the first conclusion is exactly half the free coefficient times the original scale. The second avoids the phase entirely. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {s t dS dT A P Q R : ℂ} {B z Z w a : ℝ}

structure ProbeTests (s t dS dT A P Q R : ℂ) (B z Z w a : ℝ) : Prop where
  size : 2 ≤ B
  free : 0 < z
  wave : 0 < w
  detects : 0 < ‖dT‖
  conserved : 4*B*‖dS‖ ≤ ‖dT‖
  residual : 4*B*‖s*dS+t*dT‖ ≤ (‖s‖+‖t‖)*‖dT‖
  derivative : 0 < Z ∧ Z ≤ 5*z/4
  leading : 15*z ≤ A.re
  cross : ‖P‖ ≤ B*z ∧ ‖Q‖ ≤ B*z ∧ ‖R‖ ≤ B*z
  compare : |a*Z-w*mixedRead s t A P Q R| ≤ w*(‖s‖^2+‖t‖^2)*z

theorem ProbeTests.lower (p : ProbeTests s t dS dT A P Q R B z Z w a) :
    8*w*‖s‖^2 ≤ a ∧ 6*w*(‖s‖^2+‖t‖^2) ≤ a := by
  have mix := divergence_control p.size p.detects p.conserved p.residual
  have m := (mixing_control p.size mix).2
  have hw := p.wave
  have hz := p.free
  have y := mixed_lower p.size p.free mix p.leading p.cross.1 p.cross.2.1 p.cross.2.2
  have h := (abs_le.mp p.compare).1
  have mn := mul_le_mul_of_nonneg_left m (mul_pos hw hz).le
  have l : 10*w*‖s‖^2*z ≤ a*Z := by
    linarith only [h,mn,mul_le_mul_of_nonneg_left y hw.le,
      show 0 ≤ w*‖s‖^2*z by positivity]
  have h1 : 8*w*‖s‖^2 ≤ a := by
    apply le_of_mul_le_mul_right _ p.derivative.1
    linarith only [l,mul_le_mul_of_nonneg_left p.derivative.2
      (show 0 ≤ 8*w*‖s‖^2 by positivity)]
  exact ⟨h1,by linarith only [h1,mul_le_mul_of_nonneg_left m hw.le,
    show 0 ≤ w*‖s‖^2 by positivity]⟩

#print axioms XuGap.SelectedSector.ProbeTests
#print axioms XuGap.SelectedSector.ProbeTests.lower
end XuGap.SelectedSector
