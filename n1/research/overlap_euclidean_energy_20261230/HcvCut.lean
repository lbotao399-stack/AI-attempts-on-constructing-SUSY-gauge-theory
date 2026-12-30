import HcvClaim
import OsClockMerge
import PwrNat

/-!
# Cut off the logarithm near zero before exponentiating
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection HeatPower EuclideanEnergy Complex
namespace HeatCurve
variable {T : Theory}

def cut (δ : ℝ) (w z : ℂ) :=
  z * Complex.exp (w * (-I * ↑(Real.log (max ‖z‖ δ))))

def phase (w z : ℂ) := clock w.re z * heatPoint w.im.toNNReal z

theorem modulus (δ : ℝ) (w z : ℂ) :
    ‖cut δ w z‖ = ‖z‖ * Real.exp (w.im * Real.log (max ‖z‖ δ)) := by
  rw [cut,norm_mul,norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem point {w : ℂ} (hw : 0 < w.im) {z : ℂ} {δ : ℝ} (d : 0 < δ) (e : δ ≤ ‖z‖) :
    cut δ w z = phase w z := by
  rw [cut,max_eq_left e,phase,clock,heatPoint,Real.coe_toNNReal _ hw.le,
    Real.rpow_def_of_pos (d.trans_le e),Complex.ofReal_exp,Complex.ofReal_mul,
    mul_assoc,← Complex.exp_add]
  congr 2
  have a := Complex.re_add_im w
  conv => lhs; lhs; rw [← a]
  ring_nf
  simp [Complex.I_sq]

theorem error {w : ℂ} (hw : 0 < w.im) (z : ℂ) {δ : ℝ} (d : 0 < δ) (h : δ ≤ 1) :
    ‖phase w z - cut δ w z‖ ≤ δ + δ := by
  rcases le_total δ ‖z‖ with e|e
  · rw [point hw d e,sub_self,norm_zero]; positivity
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [phase,norm_mul,clock_norm,heatPoint,Complex.norm_real,Real.norm_of_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one
      (norm_nonneg z) (e.trans h) w.im.toNNReal.coe_nonneg)).trans e
  · rw [modulus,max_eq_right e]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hw.le (Real.log_nonpos d.le h)))).trans e

#print axioms HeatCurve.cut
#print axioms HeatCurve.phase
#print axioms HeatCurve.modulus
#print axioms HeatCurve.point
#print axioms HeatCurve.error
end HeatCurve
