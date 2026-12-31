import MtbClaim
import MctEnd

/-!
# Linear extension recovers all finite column readings exactly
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

def levels (p : ∀ q, 0 < r q) (h : Tendsto r atTop (𝓝 0)) (z : MatrixLimits F r D) :
    Levels n := ⟨r,fun q => maps (D q),p,h,(matrix F p h).mpr z⟩

theorem column_word (S : Schwinger) (o : Ops) (D : Table n)
    (b : Fin k → Bool) (t : Fin k → Width n) (f : Fin k → Test) :
    columnWord S o D b t f = LevelReadings.words S o (maps D) b
      (fun j => SectorMoments.labels n (t j)) f := by
  unfold columnWord LevelReadings.words
  simp only [maps,Basis.constr_basis]

theorem two_read (p : ∀ q, 0 < r q) (h : Tendsto r atTop (𝓝 0)) (z : MatrixLimits F r D)
    (i j : Width n) (f : Probe w) (q : ℕ) :
    two S o (D q) (r q) i j f =
      twoAt S o (levels p h z) (SectorMoments.labels n i) (SectorMoments.labels n j) f q := by
  rw [two,column_word]
  have e : (fun l => SectorMoments.labels n (![i,j] l)) =
      ![SectorMoments.labels n i,SectorMoments.labels n j] := by funext l; fin_cases l <;> rfl
  rw [e]
  rfl

theorem four_read (p : ∀ q, 0 < r q) (h : Tendsto r atTop (𝓝 0)) (z : MatrixLimits F r D)
    (i j : Width n) (k : ℕ) (f g : Probe w) (q : ℕ) :
    four S o (D q) (r q) i j k f g =
      fourAt S o (levels p h z) (SectorMoments.labels n i) (SectorMoments.labels n j) k f g q := by
  rw [four,column_word]
  have e : (fun l => SectorMoments.labels n (![j,i,i,j] l)) =
      ![SectorMoments.labels n j,SectorMoments.labels n i,
        SectorMoments.labels n i,SectorMoments.labels n j] := by funext l; fin_cases l <;> rfl
  rw [e]
  rfl

#print axioms MeanScaling.levels
#print axioms MeanScaling.column_word
#print axioms MeanScaling.two_read
#print axioms MeanScaling.four_read
end MeanScaling
