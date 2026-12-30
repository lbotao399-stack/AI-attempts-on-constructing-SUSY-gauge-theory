import SeaZero.Secant

/-! Signed change of normalized coefficients at the endpoint. The two partition functions in the denominator are the original ones at m and at zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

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
variable (r : FixedRegulator)

def slope (i : Fin (depth r+1)) (m : ℝ) : ℂ :=
  ((stage r i.val).Z.re : ℂ) *
    ((volume r 0 : ℂ) * slopeFactor _ i m - (slopeZ r m : ℂ) * factor _ i 0) /
    ((volume r m : ℂ) * (volume r 0 : ℂ))

theorem coordinate_cont (i : Fin (depth r+1)) :
    ContinuousAt (coordinate r i) 0 := by
  have hv : (volume r 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (volume_pos r).ne'
  exact ((weight_cont _ i).continuousAt.mul continuousAt_const).div
    (Complex.continuous_ofReal.comp (volume_continuous r)).continuousAt hv

theorem slope_at (i : Fin (depth r+1)) : ContinuousAt (slope r i) 0 := by
  have hv : (volume r 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (volume_pos r).ne'
  exact (continuousAt_const.mul
    ((continuousAt_const.mul (slope_cont _ i).continuousAt).sub
     ((Complex.continuous_ofReal.comp (slopeZ_continuous r)).continuousAt.mul
       continuousAt_const))).div
    ((Complex.continuous_ofReal.comp (volume_continuous r)).continuousAt.mul
      continuousAt_const) (mul_ne_zero hv hv)

theorem coordinate_sub (i : Fin (depth r+1)) {m : ℝ} (hm : volume r m ≠ 0) :
    coordinate r i m - coordinate r i 0 = (m:ℂ) * slope r i m := by
  have h0 : (volume r 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (volume_pos r).ne'
  have h1 : (volume r m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have a := factor_sub _ i m
  have b := congrArg Complex.ofReal (volume_sub r m)
  rw [Complex.ofReal_sub,Complex.ofReal_mul] at b
  unfold coordinate slope
  field_simp
  rw [show factor _ i m = _ from sub_eq_iff_eq_add.mp a,
      show (volume r m : ℂ) = _ from sub_eq_iff_eq_add.mp b]
  ring

theorem grid_coord_limit (i : Fin (depth r+1)) :
    Tendsto (fun j => coordinate r i (grid j)) atTop (𝓝 (coordinate r i 0)) :=
  (coordinate_cont r i).tendsto.comp grid_limit

#print axioms XuGap.SeaZero.slope
#print axioms XuGap.SeaZero.coordinate_cont
#print axioms XuGap.SeaZero.slope_at
#print axioms XuGap.SeaZero.coordinate_sub
#print axioms XuGap.SeaZero.grid_coord_limit

end XuGap.SeaZero
