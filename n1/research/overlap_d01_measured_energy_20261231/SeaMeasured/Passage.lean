import SeaMeasured.Stretch

/-! A polynomial separation absorbs the parent hit and the total nonsparse error. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable {X H L G n c C a b k D M T : ℝ}
theorem parent_hit {α l : ℝ} (hx : 1 ≤ X) (hh : X^5 ≤ H) (hc : 0 < c)
    (late : 1 ≤ c^2*X^5) (al : α ≤ 3) (la : 2 ≤ l) :
    X ^ (2 + α) * (c*H) ^ (-l) ≤ 1 := by
  have hp := zero_lt_one.trans_le hx
  have h := (by positivity : 0 < X^5).trans_le hh
  have p := mul_pos hc h
  have z : X^5 ≤ (c*H)^2 := by
    calc
      _ ≤ X^5 * (c^2*X^5) := le_mul_of_one_le_right (by positivity) late
      _ = (c*X^5)^2 := by ring
      _ ≤ _ := by gcongr
  have w : 1 ≤ c*H := by nlinarith only [p,z,one_le_pow₀ (n:=5) hx]
  have e := Real.rpow_le_rpow_of_exponent_le hx
    (show 2+α ≤ (↑(5:ℕ):ℝ) by push_cast;linarith)
  have q := Real.rpow_le_rpow_of_exponent_le w
    (show (↑(2:ℕ):ℝ) ≤ l by exact_mod_cast la)
  rw [Real.rpow_natCast] at e q
  rw [Real.rpow_neg p.le,← div_eq_mul_inv,div_le_one (Real.rpow_pos_of_pos p _)]
  exact e.trans (z.trans q)

theorem tail (hx : 1 ≤ X) (hh : X^5 ≤ H) (hc : 0 ≤ c)
    (late : 2*C ≤ c*X^2) (cost : T ≤ C*X^3) :
    Real.exp (-c*H+T) ≤ Real.exp (-(c*H)/2) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right late (show 0 ≤ X^3 by have := zero_le_one.trans hx;positivity)
  linarith only [h,cost,mul_le_mul_of_nonneg_left hh hc]

#print axioms XuGap.SeaMeasured.parent_hit
#print axioms XuGap.SeaMeasured.tail

end XuGap.SeaMeasured
