import SeaSquare.Observation

/-! Release the full centered selection below a basis-invariant rank threshold. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
variable (G : Selection r U I F (d+2))

theorem missing (rank : widthLow I F U b ≤ 5) (p : Profile U (2*(d+2)))
    (u : p ∉ band r U b (d+2) d) (m : ℝ) :
    pick r U I F G p m = 0 := by
  by_cases a : gaugeDensity r.beta U = 0
  · simp [pick,atom,a]
  have q : packet (G.rows p) p m = 0 := by
    by_contra nz
    have miss : ¬ 2*d ≤ SeaRoster.count (high b) p + 1 :=
      fun h => u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have h := six_free a I F b (G.fromFrame p) miss nz
    omega
  simp [pick,atom,q]

theorem same (rank : widthLow I F U b ≤ 5) :
    totalK r U I F G b d = totalK r U I F G b 0 := by
  funext m
  rw [totalK,totalK,band_all]
  exact Finset.sum_subset (Finset.subset_univ _) (fun p _ u => missing r U I F G rank p u m)

include ht hu hb in
theorem full_path (rank : widthLow I F U b ≤ 5) :
    PathBound t (centerTab r U I F t b (d+2) d) (1+surcharge d t b)
      (totalK r U I F G b 0) := by
  rw [← same r U I F G rank]
  exact band_total r U I F ht hu hb G

#print axioms XuGap.SeaSquare.missing
#print axioms XuGap.SeaSquare.same
#print axioms XuGap.SeaSquare.full_path

end XuGap.SeaSquare
