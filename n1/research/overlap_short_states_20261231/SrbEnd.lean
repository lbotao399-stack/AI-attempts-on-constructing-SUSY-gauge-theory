import SrbSize
import SrbError
import MtbEnd

/-!
# Obtain the level and sector conclusions from the same quantitative estimates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling
variable {x r : ℕ → ℝ} {δ : ℝ}
open LevelReadings LocalVacuumTests VacuumTestsFree SmoothProfiles
open SectorMoments (Width)
variable {n m : ℕ} {F : Retractions} {D : ℕ → Table n} {w : Window}
variable {S : Schwinger} {o : Ops} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

theorem columns (a : Short S o) : Columns S o := by
  intro n
  obtain ⟨x,r,F,D,R,J,O,w,d,s,b,op,ne,inc,v,t,g⟩ := a n
  exact ⟨F,r,D,R,J,O,w,d,s.pos,(small s).1,size s b,op,ne,inc,v,
    fun i j f hf => accurate s.grows (t i j f hf),
    fun i j k f g' hf hg => upper s.grows (g i j k f g' hf hg)⟩

theorem short : ShortClaim := by
  intro P E l c t
  exact column_sectors l c fun s => columns (t s)

#print axioms ShortSchedule.columns
#print axioms ShortSchedule.short
end ShortSchedule
