import SeaFour.Cover

/-! Retain two different scales in the same product estimate. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι κ : Type*} (I : Finset ι) (J : Finset κ)
variable (F : Ω → ι → Row r.geometry.n) (H : Ω → κ → Row r.geometry.n)
variable {t D R P Q M a : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu in
theorem join_rates {x y C E : ℝ} (ha : 0 < a) (hp : 0 ≤ P) (hx : 0 < x) (hy : 0 < y)
    (p : Grant r μ U I F t (C*x^2*P/a))
    (q : Grant r μ U J H t (E*y^2*P/a)) :
    UniformFour r μ U I J F H t (a*P) ((C+E)*x*y*P^2) := by
  have h := joint_grant r μ U I J F H ht hu (mul_nonneg ha.le hp) (div_pos hx hy) p q
  rwa [show a*P * (1/(x/y) * (C*x^2*P/a) + x/y * (E*y^2*P/a)) =
    (C+E)*x*y*P^2 by field_simp; ring] at h

theorem to_original {w K τ : ℝ} (top : probeMass r τ ≤ 1)
    (src : Budget r (probeMass r τ) (costAt K w τ)) (hk : 0 ≤ K)
    (hw : w ≤ Real.exp (-2*τ)) (hp : 0 ≤ P)
    (v : UniformFour r μ U I J F H (probe r τ) D P) :
    ∃ A : Ω → ℝ, Integrable A μ ∧
      (∫ z, A z ∂μ) / SeaZero.volume r 0 ≤ P * (1+2*K*Real.exp (-τ)^2) ∧
      CoversFour r U I J F H (probe r τ) D A := by
  obtain ⟨x,l⟩ := probe_between r τ
  have h := exponential_budget hk hw
    (show Budget r (probe r τ) (costAt K w τ) from (volume_order r x.le l.le top).trans src)
  obtain ⟨A,i,b,s⟩ := v
  refine ⟨A,i,?_,s⟩
  rw [div_le_iff₀ (volume_pos r),mul_assoc P]
  exact b.trans (mul_le_mul_of_nonneg_left h hp)

#print axioms XuGap.SeaFour.join_rates
#print axioms XuGap.SeaFour.to_original

end XuGap.SeaFour
