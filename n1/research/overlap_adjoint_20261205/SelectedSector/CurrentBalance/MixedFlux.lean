import SelectedSector.DivergenceTest

/-! Retain the physical relative phases in the two-current measurement. Only the leading diagonal term is compared with the nonzero free derivative. The other three terms need size bounds. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {s t x y A P Q R : ℂ} {B z : ℝ}

def mixedRead (s t A P Q R : ℂ) : ℝ :=
  (star s*s*A+star s*t*P+star t*s*Q+star t*t*R).re

theorem off_axis (hb : 2 ≤ B) (hz : 0 < z)
    (hs : ‖x‖ ≤ ‖s‖) (ht : B*‖y‖ ≤ ‖s‖) (hp : ‖P‖ ≤ B*z) :
    ‖x‖*‖y‖*‖P‖ ≤ ‖s‖^2*z := by
  have h : 0 ≤ B := by linarith
  calc
    _ ≤ ‖s‖*‖y‖*(B*z) := by gcongr
    _ = ‖s‖*(B*‖y‖)*z := by ring
    _ ≤ ‖s‖*‖s‖*z := by gcongr
    _ = _ := by ring

theorem mixed_lower (hb : 2 ≤ B) (hz : 0 < z) (mix : B*‖t‖ ≤ ‖s‖)
    (lead : 15*z ≤ A.re) (p : ‖P‖ ≤ B*z) (q : ‖Q‖ ≤ B*z) (u : ‖R‖ ≤ B*z) :
    12*‖s‖^2*z ≤ mixedRead s t A P Q R := by
  have h1 := Complex.abs_re_le_norm (star s*t*P)
  have h2 := Complex.abs_re_le_norm (star t*s*Q)
  have h3 := Complex.abs_re_le_norm (star t*t*R)
  simp only [norm_mul,norm_star] at h1 h2 h3
  rw [mul_comm ‖t‖ ‖s‖] at h2
  have b1 := (abs_le.mp (h1.trans (off_axis hb hz le_rfl mix p))).1
  have b2 := (abs_le.mp (h2.trans (off_axis hb hz le_rfl mix q))).1
  have b3 := (abs_le.mp (h3.trans (off_axis hb hz (mixing_control hb mix).1 mix u))).1
  have l : (star s*s*A).re = ‖s‖^2*A.re := by
    rw [Complex.star_def,Complex.conj_mul',←Complex.ofReal_pow,Complex.re_ofReal_mul]
  simp only [mixedRead,Complex.add_re,l]
  linarith only [b1,b2,b3,mul_le_mul_of_nonneg_left lead (sq_nonneg ‖s‖)]

#print axioms XuGap.SelectedSector.mixedRead
#print axioms XuGap.SelectedSector.off_axis
#print axioms XuGap.SelectedSector.mixed_lower
end XuGap.SelectedSector
