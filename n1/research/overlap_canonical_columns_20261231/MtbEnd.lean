import MtbRead
import MlvEnd

/-!
# The pair comparisons yield both mean limits and the fourth moments control sectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open SmoothProfiles LevelReadings VacuumTestsFree LocalVacuumTests
open SectorMoments (Width)
variable {n m k : ℕ} {w : Window} {F : Retractions} {r : ℕ → ℝ} {D : ℕ → Table n}
variable {S : Schwinger} {o : Ops} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

theorem as_mean (b : MeanColumns S o) : LocalMean S o := by
  intro n
  obtain ⟨F,r,D,R,J,O,w,d,p,h,z,op,ne,inc,u,t⟩ := b n
  exact ⟨levels p h z,R,J,O,w,d,op,ne,inc,u,fun i j f a =>
    (t i j f a).congr (two_read p h z i j f)⟩

theorem as_local (b : Columns S o) : LocalLimits S o := by
  intro n
  obtain ⟨F,r,D,R,J,O,w,d,p,h,z,op,ne,inc,u,t,g⟩ := b n
  refine ⟨levels p h z,R,J,O,w,d,op,ne,inc,u,fun i j f a =>
    ⟨(t i j f a).congr (two_read p h z i j f),?_⟩⟩
  intro k f' a' c hc
  filter_upwards [g i j k f f' a a' c hc] with q hq
  rw [four_read p h z i j k f f' q] at hq
  exact hq

theorem column_mean : ColumnMeanClaim := by
  intro P E pt der rf h
  exact local_mean pt der rf fun s => as_mean (h s)

theorem column_sectors : ColumnSectorClaim := by
  intro P E l c h
  have a := fun s => as_local (h s)
  have m := local_mean l.points l.der l.refl fun s => mean_only (a s)
  exact ⟨m.1,m.2,local_sectors l c a⟩

#print axioms MeanScaling.as_mean
#print axioms MeanScaling.as_local
#print axioms MeanScaling.column_mean
#print axioms MeanScaling.column_sectors
end MeanScaling
