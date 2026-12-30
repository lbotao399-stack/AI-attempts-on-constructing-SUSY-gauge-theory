import FdLawTests
import FdEnergyClaim

/-!
# Unique field construction and exactness of the scalar tests on positive words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

def EntriesClaim : Prop :=
  ∀ {T : Theory} {I : Type} {E : I → T.U.smooth} {K : Kernel T I} {F : OperatorField T},
    LocalCore.Total T.U (Submodule.span ℂ (Set.range E)) → Reads E K F →
    (StarData K ↔ WordStar (withField T F) E) ∧
    (Adjoints (withField T F) →
      (MoveData E K ↔ WordMove (withField T F) E) ∧
      (LorentzData E K ↔ WordLorentz (withField T F) E) ∧
      (LocalData E K ↔ WordLocal (withField T F) E))

def KernelConstruction : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    let W := Submodule.span ℂ (Set.range E)
    T.U.SpectrumIn forwardCone → LocalCore.Total T.U W → Core T W →
    FiniteBound E K → AtomicTime E K →
    ∃! F : OperatorField T, Reads E K F ∧ Bound (withField T F)

def KernelLaws : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    let W := Submodule.span ℂ (Set.range E)
    T.U.SpectrumIn forwardCone → LocalCore.Total T.U W → Core T W →
    FiniteBound E K → AtomicTime E K → StarData K → MoveData E K →
    LorentzData E K → LocalData E K → ∃! F : OperatorField T,
      let S := withField T F
      Reads E K F ∧ Bound S ∧ Adjoints S ∧ Translations S ∧ Regular S W ∧
        LorentzCorner.Covariant S ∧ Graded S ∧ Commutator S ∧ EnergyBound S

#print axioms FieldReconstruction.EntriesClaim
#print axioms FieldReconstruction.KernelConstruction
#print axioms FieldReconstruction.KernelLaws
end FieldReconstruction
