import SorClaim

/-!
# Free-level words with derivatives taken before reflection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}

abbrev Index := Fin 4 → ℕ

abbrev Components (n : ℕ) :=
  (γ : Index) → Label.dim n →ₗ[ℂ] Label.dim (n - 2 * order γ)

def test (b : Bool) (h : Test) : Test := if b then FieldNodes.theta h else h

def label (o : Ops) (b : Bool) (v : Label) : Label := if b then o.star v else v

def words (S : Schwinger) (o : Ops) (T : Components n) (b : Fin k → Bool)
    (V : Fin k → Label.dim n) (h : Fin k → Test) : ℂ :=
  ∑ γ ∈ Fintype.piFinset (fun _ : Fin k => multi n),
    S k (fun i => label o (b i) (T (γ i) (V i)))
      (fun i => test (b i) (pd (γ i) (h i)))

def ExpansionClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o → ReflectionClauses S G o →
    DerivativeClause G o → ∀ {n k} (T : Components n) (b : Fin k → Bool)
    (V : Fin k → Label.dim n) (h : Fin k → Test), TimeOrdered (fun i => test (b i) (h i)) →
    S k (fun i => label o (b i) (oneLabel o T (V i))) (fun i => test (b i) (h i)) =
      words S o T b V h

#print axioms LevelReadings.Index
#print axioms LevelReadings.Components
#print axioms LevelReadings.test
#print axioms LevelReadings.label
#print axioms LevelReadings.words
#print axioms LevelReadings.ExpansionClaim
end LevelReadings
