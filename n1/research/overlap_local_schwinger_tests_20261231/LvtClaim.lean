import VfsClaim

/-!
# Local zero-integral tests on an arbitrary open observation region
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}

def Blind (O : Set E4) (w : Window) (S : Schwinger) (o : Ops) (V : Label) : Prop :=
  ∀ f : Probe w, tsupport f.f ⊆ O → S 2 (PointProfiles.pairLabels o V V) (twice 1 f) = 0

def LocalClaim : Prop :=
  ∀ {w : Window} {O : Set E4}, IsOpen O → O.Nonempty → O ⊆ inside w →
    ∀ {S : Schwinger} {G : Points} {o : Ops} {M : Mixture},
    PointClauses S G o → TranslationClause G → RotationClauses G o →
    ReflectionClauses S G o → Built S G o M → VacuumUnique M.T →
    ∀ {V : Label}, Centered G V → (Blind O w S o V ↔ V ∈ FieldNodes.null G)

#print axioms LocalVacuumTests.Blind
#print axioms LocalVacuumTests.LocalClaim
end LocalVacuumTests
