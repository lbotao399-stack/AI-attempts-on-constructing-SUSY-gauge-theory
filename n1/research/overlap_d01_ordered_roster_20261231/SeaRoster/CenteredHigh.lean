import SeaRoster.Centered
import SeaRoster.HighSum

/-! The exact centered high price is the frame square norm divided by the cut. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
include ht hu hb cap in
theorem centered_high (a : gaugeDensity r.beta U ≠ 0) :
    ∑ u : Colour U, ∑ v, marked (high b) u v (onlyCenter I F t u v) ≤ D/b := by
  have ax : Active r.beta U t := ⟨a,ht,hu⟩
  have h (u : Colour U) :
      ∑ v, marked (high b) u v (onlyCenter I F t u v) ≤ 1/b * area I F U u := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [marked,onlyCenter,if_pos rfl,Bool.or_self]
      split
      · exact mul_le_mul_of_nonneg_right (height_cost ax hb u ‹_›) (area_nn _ _ _ _)
      exact mul_nonneg (by positivity) (area_nn _ _ _ _)
    intro v _ e
    simp [marked,onlyCenter,Ne.symm e]
  apply le_trans (Finset.sum_le_sum (fun u _ => h u))
  rw [← Finset.mul_sum,← Finset.sum_subtype (spectrumRows U) (by simp) (area I F U),area_total,
    one_div,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right cap hb.le

theorem centered_sum (t : ℝ) :
    ∑ u : Colour U, ∑ v, onlyCenter I F t u v =
      ∑ c ∈ spectrumRows U, weightAt I F U t c := by
  simp only [onlyCenter,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact (Finset.sum_subtype _ (by simp) (weightAt I F U t)).symm

#print axioms XuGap.SeaRoster.centered_high
#print axioms XuGap.SeaRoster.centered_sum

end XuGap.SeaRoster
