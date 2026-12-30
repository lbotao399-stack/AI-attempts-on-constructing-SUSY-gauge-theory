import SeaIsotropy.Choices
import SeaIsotropy.Young

/-! The dominating function is independent of the second row, both mass selections and the observed height. -/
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
variable (r : FixedRegulator) {t R : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (f : Row r.geometry.n) (U : r.gaugeConfig)

def envelope (r : FixedRegulator) (t R : ℝ) (f : Row r.geometry.n) (U : r.gaugeConfig) :=
  1/(2*R) * (density r t U - density r 0 U) + R/2 * energy r t f U

include ht hu

theorem slices_energy :
    ∑ c ∈ spectrumRows U, density r t U * speed U t (dual f) c ^ 2 =
      energy r t f U := by
  by_cases e : gaugeDensity r.beta U = 0
  · simp [energy,density,e]
  rw [← Finset.mul_sum,work_total (show Active r.beta U t from ⟨e,ht,hu⟩),energy]

theorem dominate (hr : 0 < R) (p : Choice U t) :
    change r t f U p ≤ envelope r t R f U := by
  have d := sub_nonneg.mpr (baseline r U ht hu)
  have b := density_nn r U ht hu
  apply le_trans (Finset.sum_le_sum (s:=spectrumRows U) (fun c hc =>
    split_cost (mul_nonneg d (sq_nonneg _)) (mul_nonneg b (sq_nonneg _)) hr
      (closed_chord r f (p.right c) U ht hu (p.left_mem c hc) (p.right_mem c hc) hc)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    slices_energy r ht hu f U,envelope]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right d p.size) (by positivity)) le_rfl

#print axioms XuGap.SeaIsotropy.envelope
#print axioms XuGap.SeaIsotropy.slices_energy
#print axioms XuGap.SeaIsotropy.dominate

end XuGap.SeaIsotropy
