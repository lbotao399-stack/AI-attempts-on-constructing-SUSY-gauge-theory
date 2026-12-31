import SeaRoster.Assembly
import SeaRoster.Uniform
import SeaRoster.Scaling

/-! A single integrable charge, separately for every mass mesh and every profile. -/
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
def tab (t b : ℝ) (j s : ℕ) :=
  ∑ p ∈ band r U b j s, ceilingAt r U I F t p

include ht hu hb cap in
theorem tab_bound (j s : ℕ) :
    tab r U I F t b j s ≤
      density r t U * allowance (unrestricted r I F U t) (tariff D b) j s := by
  unfold tab ceilingAt
  rw [← Finset.mul_sum]
  by_cases a : gaugeDensity r.beta U = 0
  · simp [density,a]
  exact mul_le_mul_of_nonneg_left (band_sum r U I F ht hu hb cap a j s)
    (density_nn r U ht hu)

include ht hu hb cap in
theorem first_moment (s : ℕ) :
    tab r U I F t b (s+2) s ≤ markup s D (tariff D b) * power r U I F t :=
  (tab_bound r U I F ht hu hb cap (s+2) s).trans
    (scale_two s (tariff_nn ((massSq_nn r I F).trans cap) hb) (two_price r U I F ht hu cap))

include ht hu in
theorem tab_nn (b : ℝ) (j s : ℕ) : 0 ≤ tab r U I F t b j s :=
  Finset.sum_nonneg (fun _ _ => ceiling_nn r U I F ht hu _)

#print axioms XuGap.SeaRoster.tab
#print axioms XuGap.SeaRoster.tab_bound
#print axioms XuGap.SeaRoster.first_moment
#print axioms XuGap.SeaRoster.tab_nn

end XuGap.SeaRoster
