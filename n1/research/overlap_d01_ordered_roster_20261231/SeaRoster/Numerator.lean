import SeaRoster.Selection
import SeaRoster.CenterTab

/-! Absolute matching control for each original centered field with the single sea density. -/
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
variable (P : Selection r U I F d)
def centeredAbs (t b : ℝ) (s : ℕ) :=
  density r t U * ∑ p ∈ band r U b d s, majorant (absolute (kernelEntry t)) d (P.rows p) p

def centeredSigned (t b : ℝ) (s : ℕ) :=
  (density r t U:ℂ) *
    ∑ p ∈ band r U b d s, P.coeff p * expansion (kernelEntry t) d (P.rows p) p

include ht hu in
theorem signed_abs (b : ℝ) (s : ℕ) :
    ‖centeredSigned r U I F P t b s‖ ≤ centeredAbs r U I F P t b s := by
  rw [centeredSigned,centeredAbs,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (density_nn r _ ht hu)]
  apply mul_le_mul_of_nonneg_left _ (density_nn r _ ht hu)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (P.unit p)).trans (expansion_le _ _ _ _))

include ht hu in
theorem all_abs (b : ℝ) (s : ℕ) :
    centeredAbs r U I F P t b s ≤ centerTab r U I F t b d s := by
  by_cases a : gaugeDensity r.beta U = 0
  · simp [centeredAbs,centerTab,density,a]
  have ax : Active r.beta U t := ⟨a,ht,hu⟩
  apply mul_le_mul_of_nonneg_left _ (density_nn r _ ht hu)
  exact Finset.sum_le_sum fun p _ => dominate (FromFrame I F)
    (absolute_nn (kernelEntry t)) (onlyCenter_nn I F t)
      (kernel_cap ax I F) d (P.rows p) p (P.fromFrame p)

#print axioms XuGap.SeaRoster.centeredAbs
#print axioms XuGap.SeaRoster.centeredSigned
#print axioms XuGap.SeaRoster.signed_abs
#print axioms XuGap.SeaRoster.all_abs

end XuGap.SeaRoster
