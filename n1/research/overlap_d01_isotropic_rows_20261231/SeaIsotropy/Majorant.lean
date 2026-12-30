import SeaIsotropy.Maximum

/-! The supremum is taken before integration. The measurable observation may lie below it without attaining it. -/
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
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {y e L : ℝ} (hy : 0 < y) (hu : y ≤ 1) (b : Budget r y e)
    (hp : 0 < L) (hd : massSq r I F ≤ L^2)

include hy hu b hp hd

theorem bound_selection {E : Type*} [NormedAddCommGroup E] {G : r.gaugeConfig → E}
    (hm : AEStronglyMeasurable G (linkMeasure r.geometry.n))
    (hh : ∀ᵐ U ∂linkMeasure r.geometry.n, ENNReal.ofReal ‖G U‖ ≤ worst r I F (y/2) U) :
    Integrable G (linkMeasure r.geometry.n) ∧
    (∫ U, ‖G U‖ ∂linkMeasure r.geometry.n) / SeaZero.volume r 0 ≤
      L*e / (Real.sqrt 6 * (r.geometry.n:ℝ)^2*y) := by
  obtain ⟨i,c,h⟩ := maximum r I F hy hu b hp hd
  have s : ∀ᵐ U ∂linkMeasure r.geometry.n, ‖G U‖ ≤ cover r I F y L U := by
    filter_upwards [hh] with U hU
    exact (ENNReal.ofReal_le_ofReal_iff (cover_nn r I F hy hu hp U)).mp (hU.trans (h U))
  have p := i.mono' hm s
  exact ⟨p,(div_le_div_of_nonneg_right (integral_mono_ae p.norm i s) (volume_pos r).le).trans c⟩

theorem maximum_lintegral :
    (∫⁻ U, worst r I F (y/2) U ∂linkMeasure r.geometry.n) ≤
      ENNReal.ofReal ((L*e / (Real.sqrt 6 * (r.geometry.n:ℝ)^2*y)) * SeaZero.volume r 0) := by
  obtain ⟨i,c,h⟩ := maximum r I F hy hu b hp hd
  apply le_trans (lintegral_mono (g:=fun U => ENNReal.ofReal (cover r I F y L U)) h)
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall
    (cover_nn r I F hy hu hp))]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (volume_pos r)).mp c)

#print axioms XuGap.SeaIsotropy.bound_selection
#print axioms XuGap.SeaIsotropy.maximum_lintegral

end XuGap.SeaIsotropy
