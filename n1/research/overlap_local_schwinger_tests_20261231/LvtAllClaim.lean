import LvtClaim

/-!
# Detecting all profile zeros locally needs no vacuum uniqueness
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

def GlobalClaim : Prop :=
  ∀ {w : Window} {O : Set E4}, IsOpen O → O.Nonempty → O ⊆ inside w →
    ∀ {S : Schwinger} {G : Points} {o : Ops} {M : Mixture},
    PointClauses S G o → Built S G o M →
    ∀ {V : Label}, Blind O w S o V ↔ Invisible S o V

#print axioms LocalVacuumTests.GlobalClaim
end LocalVacuumTests
