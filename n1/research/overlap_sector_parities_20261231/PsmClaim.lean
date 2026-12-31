import PsfClaim
import OnecClaim
import SfrData

/-!
# Retain the same selected vacuum family and its two infinite sign spaces
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ParitySectors

variable {T : Theory} {v : T.H} {p : Bool}
variable {P : Programme} {E : Euclid P}
open SourcedLimits SectorTests FrameRotation
open ShortSchedule

def GradedLimit {tr : Trajectory} {R : Renormalization tr} (s : Selection R)
    (M : Mixture) (C : Central M.T) : Prop :=
  ∃ (F : C.Λ → Sector M.T) (G : Readings M C),
    Selected s M C F ∧ Decomposes (family C F) ∧
    IsLatticeLimit (R.sub s.p s.c s.hp s.hc) (asVacua M C F G) ∧
      ∀ᵐ x ∂C.μ, PureWightman (F x).theory ∧ SYM (F x).theory ∧
        NoNumber (F x).theory ∧ Good (F x).theory ∧ Both (F x).theory

def GradedClaim : Prop :=
  ∀ {tr : Trajectory} {R : Renormalization tr} (s : Selection R)
    (M : Mixture) (C : Central M.T), StrongLimit s M C ↔ GradedLimit s M C

def ColumnClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E → P.VacuumEnergyZero →
    (∀ s, Dynamics (P.limit s).T) → FixedFrame P →
    ∀ (s : Selection P.R) (C : Central (P.limit s).T),
      ColumnTests (P.limit s) C ↔ GradedLimit s (P.limit s) C

def ShortClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    P.CurrentMultiplet → FieldEquations P E →
    (∀ s : Selection P.R, Short s.S (E.o s)) → All P

#print axioms ParitySectors.GradedLimit
#print axioms ParitySectors.GradedClaim
#print axioms ParitySectors.ColumnClaim
#print axioms ParitySectors.ShortClaim
end ParitySectors
