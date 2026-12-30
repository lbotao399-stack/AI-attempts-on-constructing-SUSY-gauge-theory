import VfoClaim

/-!
# Zero-integral probes detect the restriction modulo constants
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}

def inside (w : Window) : Set E4 := {x | w.lo < x 0 ∧ x 0 < w.hi}

def Vanish (w : Window) (F : E4 → ℂ) : Prop :=
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  ∀ f : Probe w, (∫ x, f.f x * F x) = 0

def ConstantClaim : Prop :=
  ∀ {w : Window} {F : E4 → ℂ}, Continuous F → Vanish w F →
    ∀ x ∈ inside w, ∀ y ∈ inside w, F x = F y

#print axioms VacuumTestsFree.inside
#print axioms VacuumTestsFree.Vanish
#print axioms VacuumTestsFree.ConstantClaim
end VacuumTestsFree
