import SeaRoster.Envelope
import SeaRoster.High

/-! The marked price summed over all pairs of colours. -/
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
def tariff (D b : ℝ) := (1 + 1/b) * D

theorem tariff_nn (a : 0 ≤ D) (h : 0 < b) : 0 ≤ tariff D b := by
  unfold tariff; positivity

theorem shell_sum (t : ℝ) :
    ∑ u : Colour U, ∑ v, shell I F t u v = ∑ c ∈ spectrumRows U, coat I F U t c := by
  simp only [shell,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact (Finset.sum_subtype _ (by simp) (coat I F U t)).symm

include ht hu hb cap in
theorem marked_sum (a : gaugeDensity r.beta U ≠ 0) :
    ∑ u : Colour U, ∑ v, marked (high b) u v (shell I F t u v) ≤ tariff D b := by
  have ax : Active r.beta U t := ⟨a,ht,hu⟩
  have h (u : Colour U) :
      ∑ v, marked (high b) u v (shell I F t u v) ≤ (1+1/b) * area I F U u := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [marked,shell,if_pos rfl,Bool.or_self]
      split
      · exact mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (height_cost ax hb u ‹_›)) (area_nn _ _ _ _)
      exact mul_nonneg (by positivity) (area_nn _ _ _ _)
    intro v _ e
    simp [marked,shell,Ne.symm e]
  apply le_trans (Finset.sum_le_sum (fun u _ => h u))
  rw [← Finset.mul_sum,← Finset.sum_subtype (spectrumRows U) (by simp) (area I F U),area_total]
  exact mul_le_mul_of_nonneg_left cap (by positivity)

#print axioms XuGap.SeaRoster.tariff
#print axioms XuGap.SeaRoster.tariff_nn
#print axioms XuGap.SeaRoster.shell_sum
#print axioms XuGap.SeaRoster.marked_sum

end XuGap.SeaRoster
