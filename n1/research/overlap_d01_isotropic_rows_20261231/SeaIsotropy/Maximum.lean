import SeaIsotropy.Uniform
import SeaIsotropy.Radius

/-! Fieldwise worst case as a pointwise supremum. Measurability is needed only for a quantity actually integrated. -/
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

def worst (t : ℝ) (U : r.gaugeConfig) : ENNReal :=
  ⨆ (p : Choice U t) (a : ℝ → ι → ℂ) (_ : ∀ c ∈ spectrumRows U, ∑ i ∈ I, ‖a c i‖^2 ≤ 1),
    ENNReal.ofReal (adaptive r t U (fun c => synthesis I F (a c)) p)

def cover (y L : ℝ) :=
  common r (y/2) (splitRadius r y / L) (aggregate r I F (y/2))

include hy hu b hp hd in
theorem maximum :
    Integrable (cover r I F y L) (linkMeasure r.geometry.n) ∧
    (∫ U, cover r I F y L U ∂linkMeasure r.geometry.n) / SeaZero.volume r 0 ≤
      L*e / (Real.sqrt 6 * (r.geometry.n:ℝ)^2*y) ∧
    ∀ U, worst r I F (y/2) U ≤ ENNReal.ofReal (cover r I F y L U) := by
  obtain ⟨i,c,h⟩ := frame_majorant r (half_pos hy) (half_lt_self hy) hu b
    (div_pos (radius_pos r hy) hp) I F (radius_budget r y hp hd)
  rw [radius_cost] at c
  exact ⟨i,c,fun U => iSup_le fun p => iSup_le fun a => iSup_le fun q =>
    ENNReal.ofReal_le_ofReal (h U p a q)⟩

include hy hu hp in
theorem cover_nn (U : r.gaugeConfig) :
    0 ≤ cover r I F y L U := by
  have z := half_pos hy
  have u := (half_lt_self hy).le.trans hu
  have d := sub_nonneg.mpr (baseline r U z u)
  have a := density_nn r U z u
  have m : 0 ≤ aggregate r I F (y/2) U :=
    Finset.sum_nonneg fun _ _ => mul_nonneg a (work_nonneg U _ _)
  have p := radius_pos r hy
  unfold cover common
  positivity

#print axioms XuGap.SeaIsotropy.worst
#print axioms XuGap.SeaIsotropy.cover
#print axioms XuGap.SeaIsotropy.maximum
#print axioms XuGap.SeaIsotropy.cover_nn

end XuGap.SeaIsotropy
