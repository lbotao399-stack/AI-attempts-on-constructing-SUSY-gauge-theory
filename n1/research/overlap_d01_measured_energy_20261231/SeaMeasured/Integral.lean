import SeaMeasured.Widths

/-! Using a direct energy estimate after the signed cancellations. -/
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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : Ω → ι → Row r.geometry.n)
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {t D R H P K η τ a : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
variable (hi : Integrable (effort r U I F t) μ)
    (h : (∫ z, effort r U I F t z ∂μ) ≤ H * SeaZero.volume r t)
include law hi h

theorem constant_price (D : ℝ) :
    Integrable (constantBill r U I F t 1 D) μ ∧
    (∫ z, constantBill r U I F t 1 D z ∂μ) ≤ (D/2 + H/2) * SeaZero.volume r t := by
  have s := ((pulled_finite r μ U law t).mul_const (1*D)).const_mul (1/(2*1:ℝ))
  have p := hi.const_mul (1/2:ℝ)
  refine ⟨s.add p,?_⟩
  unfold constantBill splitBound
  rw [integral_add s p,integral_const_mul,integral_mul_const,integral_const_mul,
    pulled_mass r μ U law]
  linarith only [h]

theorem change_price (D : ℝ) (hp : 0 < η) :
    Integrable (pathBill r U I F t 1 D η) μ ∧
    (∫ z, pathBill r U I F t 1 D η z ∂μ) ≤
      D/η * (SeaZero.volume r t - SeaZero.volume r 0) + η * H * SeaZero.volume r t := by
  have s := (((pulled_finite r μ U law t).sub
    (pulled_finite r μ U law 0)).mul_const (1*D)).const_mul (1/(2*(1*η)))
  have p := hi.const_mul (1*η/2)
  refine ⟨(s.add p).const_mul _,?_⟩
  simp only [Pi.sub_apply] at s
  unfold pathBill splitBound
  rw [integral_const_mul,integral_add s p,integral_const_mul,integral_mul_const,
    integral_const_mul,pulled_change r μ U law]
  simp only [one_mul]
  apply le_trans (b:=D/η * (SeaZero.volume r t - SeaZero.volume r 0) +
    η * (∫ z, effort r U I F t z ∂μ))
  · exact le_of_eq (by field_simp;ring)
  rw [mul_assoc η]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp.le)

#print axioms XuGap.SeaMeasured.constant_price
#print axioms XuGap.SeaMeasured.change_price

end XuGap.SeaMeasured
