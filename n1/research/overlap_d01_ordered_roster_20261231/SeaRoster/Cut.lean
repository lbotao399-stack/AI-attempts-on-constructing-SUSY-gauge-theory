import SeaRoster.Visible
import SeaRoster.Selection

/-! The entire omitted part is supported where six distinct low columns are visible. -/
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
variable (G : Selection r U I F (d+2))
def thin (b : ℝ) :=
  ∀ p, (seen U (G.rows p) b).card ≤ 5

theorem thin_of_rank (h : (bottom U b).card ≤ 5) : thin r U I F G b :=
  fun _ => (Finset.card_filter_le _ _).trans h

theorem missed_term (h : thin r U I F G b) (p : Profile U (2*(d+2)))
    (u : p ∉ band r U b (d+2) d) (m : ℝ) :
    term r U I F G p m = 0 := by
  have z : slice (G.rows p) p m = 0 := by
    by_contra e
    have v := low_count p b
    have q := (seen_rank _ _ b e).trans (h p)
    exact u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  simp [term,atomAt,z]

theorem no_loss (h : thin r U I F G b) :
    rawTotal r U I F G b d = rawTotal r U I F G b 0 := by
  funext m
  rw [rawTotal,rawTotal,band_all]
  exact Finset.sum_subset (Finset.subset_univ _) (fun p _ u => missed_term r U I F G h p u m)

include ht hu hb cap in
theorem full_bound (h : thin r U I F G b) :
    PathBound t (markup d D (tariff D b) * power r U I F t)
      (1+3*((d+2:ℕ):ℝ)) (rawTotal r U I F G b 0) := by
  rw [← no_loss r U I F G h]
  exact inflate (total_path r U I F ht hu G b d)
    (first_moment r U I F ht hu hb cap d)

#print axioms XuGap.SeaRoster.thin
#print axioms XuGap.SeaRoster.thin_of_rank
#print axioms XuGap.SeaRoster.missed_term
#print axioms XuGap.SeaRoster.no_loss
#print axioms XuGap.SeaRoster.full_bound

end XuGap.SeaRoster
