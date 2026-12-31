import MctClaim

/-!
# The scaling tests written solely on independent columns with finite indices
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

def columnWord (S : Schwinger) (o : Ops) (D : Table n)
    (b : Fin k → Bool) (t : Fin k → Width n) (f : Fin k → Test) : ℂ :=
  ∑ γ ∈ Fintype.piFinset (fun _ : Fin k => multi n),
    S k (fun j => label o (b j) (atIndex D (γ j) (t j)))
      (fun j => LevelReadings.test (b j) (pd (γ j) (f j)))

def two (S : Schwinger) (o : Ops) (D : Table n) (r : ℝ)
    (i j : Width n) (f : Probe w) : ℂ :=
  columnWord S o D ![true,false] ![i,j] (pairTests r f)

def four (S : Schwinger) (o : Ops) (D : Table n) (r : ℝ)
    (i j : Width n) (k : ℕ) (f g : Probe w) : ℂ :=
  columnWord S o D ![true,false,true,false] ![j,i,i,j]
    (fourTests r (w.hi+((k:ℝ)+1)) f g)

def PairTests (S : Schwinger) (o : Ops) (r : ℕ → ℝ) (D : ℕ → Table n)
    (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ) : Prop :=
  ∀ (i j : Width n) (f : Probe w), Admissible O d f →
    Tendsto (fun q => two S o (D q) (r q) i j f) atTop
      (𝓝 (twoRef R J (SectorMoments.labels n i) (SectorMoments.labels n j) f))

def UpperTests (S : Schwinger) (o : Ops) (r : ℕ → ℝ) (D : ℕ → Table n)
    (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ) : Prop :=
  ∀ (i j : Width n) (k : ℕ) (f g : Probe w), Admissible O d f → Admissible O d g →
    HeatLimit.Upper (fun q => (four S o (D q) (r q) i j k f g).re)
      (fourRef R J (SectorMoments.labels n i) (SectorMoments.labels n j) k f g).re

def MeanColumns (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (F : Retractions) (r : ℕ → ℝ) (D : ℕ → Table n) (R : Reference)
    (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ MatrixLimits F r D ∧
    IsOpen O ∧ O.Nonempty ∧ O ⊆ inside w ∧ ModelsFree R J ∧
    PairTests S o r D R J O w d

def Columns (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (F : Retractions) (r : ℕ → ℝ) (D : ℕ → Table n) (R : Reference)
    (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ MatrixLimits F r D ∧
    IsOpen O ∧ O.Nonempty ∧ O ⊆ inside w ∧ ModelsFree R J ∧
    PairTests S o r D R J O w d ∧ UpperTests S o r D R J O w d

def ColumnMeanClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, PointFunctions P E → Derivatives P E →
    ReflectionPositivity P E → (∀ s : Selection P.R, MeanColumns s.S (E.o s)) →
    FreeLimitLevel P E ∧ FreeLimit P E

def ColumnSectorClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    (∀ s : Selection P.R, Columns s.S (E.o s)) →
    FreeLimitLevel P E ∧ FreeLimit P E ∧ SectorFreeLimit P

#print axioms MeanScaling.columnWord
#print axioms MeanScaling.two
#print axioms MeanScaling.four
#print axioms MeanScaling.PairTests
#print axioms MeanScaling.UpperTests
#print axioms MeanScaling.MeanColumns
#print axioms MeanScaling.Columns
#print axioms MeanScaling.ColumnMeanClaim
#print axioms MeanScaling.ColumnSectorClaim
end MeanScaling
