import SeaIsotropy.FrameEnergy
import SeaIsotropy.Increments

/-! A single integrable function dominates every allowed observation, with arbitrary choices taken before integrating. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable (r : FixedRegulator) {t y e R : ℝ} (ht : 0 < t) (u : t < y)
    (hy : y ≤ 1) (b : Budget r y e) (hr : 0 < R)

include ht u hy b hr

theorem fixed_majorant (hR : R^2 ≤ scaleD r t y) (f : Row r.geometry.n)
    (hf : ‖col f‖ ≤ 1) :
    Integrable (envelope r t R f) (linkMeasure r.geometry.n) ∧
    (∫ U, envelope r t R f U ∂linkMeasure r.geometry.n) / SeaZero.volume r 0 ≤ e / (2*R) ∧
    ∀ U, ∀ p : Choice U t, change r t f U p ≤ envelope r t R f U := by
  have hu := u.le.trans hy
  have ih := energy_integrable r ht hu f
  exact ⟨common_integrable r ih t R,
    budget_control r ht u hy ih (fixed_bill r ht u hy f hf) hr (by simpa using hR) b,
    fun U p => dominate r ht hu f U hr p⟩

theorem frame_majorant {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
    (hR : R^2 * massSq r I F ≤ scaleD r t y) :
    Integrable (common r t R (aggregate r I F t)) (linkMeasure r.geometry.n) ∧
    (∫ U, common r t R (aggregate r I F t) U ∂linkMeasure r.geometry.n) /
        SeaZero.volume r 0 ≤ e / (2*R) ∧
    ∀ U, ∀ p : Choice U t, ∀ a : ℝ → ι → ℂ,
    (∀ c ∈ spectrumRows U, ∑ i ∈ I, ‖a c i‖^2 ≤ 1) →
    adaptive r t U (fun c => synthesis I F (a c)) p ≤ common r t R (aggregate r I F t) U := by
  have hu := u.le.trans hy
  have ih := aggregate_integrable r I F ht hu
  exact ⟨common_integrable r ih t R,
    budget_control r ht u hy ih (aggregate_bill r I F ht u hy) hr hR b,
    fun U p a q => adaptive_le r t U _ p ht hu (aggregate_bound r I F ht hu U a q) hr⟩

#print axioms XuGap.SeaIsotropy.fixed_majorant
#print axioms XuGap.SeaIsotropy.frame_majorant

end XuGap.SeaIsotropy
