import XuGap.WardImbalanceDisk
import XuGap.WardImbalanceRays

/-!
# The extensive common scalar cancels in the original link ratios
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

theorem residual_of_split {z A B c v w X Y : ℂ} {u d L : ℝ}
    (hm : 0 < m)
    (hz : complexAt r (m*Complex.exp z) (m*Complex.exp (-z)) =
      Complex.exp (c+u*counter A B z+v)*X)
    (h₀ : complexAt r m m = Complex.exp (c+w)*Y)
    (hd : d ≤ 1/2) (hx : ‖X-1‖ ≤ d) (hy : ‖Y-1‖ ≤ d)
    (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ L) :
    residual r m A B u (2*L+4*d) z := by
  have hf : characteristic r m z =
      (Complex.exp (c+u*counter A B z+v)*X) / (Complex.exp (c+w)*Y) := by
    rw [characteristic,← diagonal_complex r m hm,hz,h₀]
  exact strip hf hd hx hy hv hw

theorem common_mixed (z C : ℂ) :
    C*(Complex.exp z * Complex.exp (-z)) = C := by
  rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

#print axioms XuGap.WardImbalance.residual_of_split
#print axioms XuGap.WardImbalance.common_mixed

end XuGap.WardImbalance
