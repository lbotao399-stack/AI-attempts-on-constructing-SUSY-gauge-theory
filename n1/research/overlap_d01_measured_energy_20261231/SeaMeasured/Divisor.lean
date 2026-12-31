import SeaMeasured.Spent

/-! A second copy of the same surplus pays for changing the normalization of the contact. -/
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
include law ht hu

theorem spent_total :
    Integrable (fun z => spent r (U z) t) μ ∧
    (∫ z, spent r (U z) t ∂μ) = 2 * (SeaZero.volume r t - SeaZero.volume r 0) := by
  have i := pulled_finite r μ U law t
  have q : Integrable (fun z => density r t (U z) - density r 0 (U z)) μ :=
    i.sub (pulled_finite r μ U law 0)
  refine ⟨q.add (i.const_mul _),?_⟩
  unfold spent
  rw [integral_add q (i.const_mul _),integral_const_mul,pulled_change r μ U law,
    pulled_mass r μ U law,increment,div_mul_cancel₀ _ (normalizer r ht hu).ne']
  ring

theorem physical_extra {G : ℝ} (d : Ω → ℝ) (hi : Integrable d μ) :
    Integrable (fun z => t*d z + spent r (U z) t * G) μ ∧
    (∫ z, t*d z + spent r (U z) t * G ∂μ) =
      t*(∫ z, d z ∂μ) + 2*(SeaZero.volume r t - SeaZero.volume r 0)*G := by
  obtain ⟨p,b⟩ := spent_total r μ U law ht hu
  refine ⟨(hi.const_mul _).add (p.mul_const _),?_⟩
  rw [integral_add (hi.const_mul _) (p.mul_const _),integral_const_mul,integral_mul_const,b]

#print axioms XuGap.SeaMeasured.spent_total
#print axioms XuGap.SeaMeasured.physical_extra

end XuGap.SeaMeasured
