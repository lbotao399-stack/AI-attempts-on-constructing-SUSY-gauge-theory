import SeaMoment.Pressure

/-! Integrate the fieldwise bound directly in the native orientation and at the original divisor. -/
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
variable (r : FixedRegulator) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1)

theorem density_eq (r : FixedRegulator) (x : ℝ) :
    density r x = fun U => (SeaZero.weighted r x U).re := by
  funext U
  simp [SeaZero.weighted,density,Complex.mul_re]

theorem reweight (r : FixedRegulator) (x : ℝ) :
    Integrable (SeaZero.weighted r x) (linkMeasure r.geometry.n) :=
  interpolate_integrable (weighted_degree r) (SeaZero.weighted_integrable r) x

theorem integrable_all (r : FixedRegulator) (x : ℝ) :
    Integrable (density r x) (linkMeasure r.geometry.n) := by
  rw [density_eq]
  exact (reweight r x).re

theorem divisor_all (r : FixedRegulator) (x : ℝ) :
    ∫ U, density r x U ∂linkMeasure r.geometry.n = SeaZero.volume r x := by
  rw [density_eq]
  exact integral_re (reweight r x)

include hx h hy

theorem growth :
    Real.exp (floorCost r.geometry.n x y) * SeaZero.volume r x ≤ SeaZero.volume r y := by
  have w := integral_mono ((integrable_all r x).const_mul
    (Real.exp (floorCost r.geometry.n x y))) (integrable_all r y)
    (exp_density r hx h hy)
  rw [integral_const_mul,divisor_all,divisor_all] at w
  exact w

theorem growth_ratio :
    Real.exp (3 * SeaHopping.rate r.geometry.n / 28 *
      (r.geometry.n:ℝ)^4 * (y^2-x^2)) ≤ SeaZero.volume r y / SeaZero.volume r x := by
  rw [le_div_iff₀ (vol_positive r hx (h.le.trans hy))]
  have g := growth r hx h hy
  rw [floorCost,slots_count] at g
  convert g using 3
  ring

#print axioms XuGap.SeaMoment.density_eq
#print axioms XuGap.SeaMoment.reweight
#print axioms XuGap.SeaMoment.integrable_all
#print axioms XuGap.SeaMoment.divisor_all
#print axioms XuGap.SeaMoment.growth
#print axioms XuGap.SeaMoment.growth_ratio

end XuGap.SeaMoment
