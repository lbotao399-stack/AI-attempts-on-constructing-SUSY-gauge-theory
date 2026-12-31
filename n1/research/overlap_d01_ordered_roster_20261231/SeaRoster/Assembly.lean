import SeaRoster.Binomial
import SeaRoster.HighSum
import SeaRoster.Total

/-! Counting all profiles with at least the required number of high slots. -/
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
def band (U : r.gaugeConfig) (b : ℝ) (j s : ℕ) :=
  Finset.univ.filter (fun p : Profile U (2*j) => 2*s ≤ count (high b) p + 1)

theorem band_all (j : ℕ) : band r U b j 0 = Finset.univ := by
  simp [band]

include ht hu hb cap in
theorem band_sum (a : gaugeDensity r.beta U ≠ 0) (j s : ℕ) :
    ∑ p ∈ band r U b j s, capAt I F t p ≤
      allowance (unrestricted r I F U t) (tariff D b) j s := by
  have h := binomial (high (U:=U) b) (fun (_ _ : Unit) => shell I F t)
    (fun _ => True) (unrestricted_nn r U I F t)
    (tariff_nn ((massSq_nn r I F).trans cap) hb) (fun _ _ => shell_nn I F t)
    (fun _ _ _ _ => le_of_eq (shell_sum r U I F t))
    (fun _ _ _ _ => marked_sum r U I F ht hu hb cap a) j (fun _ => ()) (fun _ => trivial) s
  rw [band,Finset.sum_filter]
  exact h

#print axioms XuGap.SeaRoster.band
#print axioms XuGap.SeaRoster.band_all
#print axioms XuGap.SeaRoster.band_sum

end XuGap.SeaRoster
