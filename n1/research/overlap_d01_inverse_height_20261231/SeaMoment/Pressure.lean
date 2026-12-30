import SeaMoment.Suppression
import SeaMoment.Bill

/-! A uniform positive growth floor for the original four-seam vacuum, without dividing by a zero field weight. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

def floorCost (n : ℕ) (x y : ℝ) : ℝ :=
  (y^2-x^2) * (Fintype.card (Slot n):ℝ) * SeaHopping.rate n / 112

theorem exp_field (ay : Active β U y) (hx : 0 ≤ x) (h : x ≤ y) (hn : 2 ≤ n)
    (py : 0 ≤ (vacuum U y).re) :
    Real.exp (floorCost n x y) * (vacuum U x).re ≤ (vacuum U y).re := by
  rw [← le_div_iff₀' (Real.exp_pos _),div_eq_inv_mul,← Real.exp_neg]
  have d : 0 ≤ y^2-x^2 := by nlinarith only [hx,h]
  have u : -(y^2-x^2) * deficit U ≤ (↑(4:ℕ) : ℝ) * -floorCost n x y := by
    unfold floorCost
    rw [Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left (deficit_floor ay.1 hn) d]
  rcases le_total (vacuum U x).re 0 with e|e
  · exact e.trans (by positivity)
  apply (pow_le_pow_iff_left₀ e (mul_nonneg (Real.exp_pos _).le py)
    (show (4:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow,← Real.exp_nat_mul]
  exact (exp_fourth ay h hx).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr u) (by positivity))

variable (r : FixedRegulator) (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1)
include hx h hy

theorem exp_density (U : r.gaugeConfig) :
    Real.exp (floorCost r.geometry.n x y) * density r x U ≤ density r y U := by
  by_cases z : gaugeDensity r.beta U = 0
  · simp [density,z]
  have c := hx.trans_lt h
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U z
  rw [density,density,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (exp_field (β:=r.beta) ⟨z,c,hy⟩ hx h.le r.geometry.lower (p y c hy).le)
    (gauge_density_nonnegative _ _)

#print axioms XuGap.SeaMoment.floorCost
#print axioms XuGap.SeaMoment.exp_field
#print axioms XuGap.SeaMoment.exp_density

end XuGap.SeaMoment
