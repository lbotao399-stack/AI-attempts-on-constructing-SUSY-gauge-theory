import FdLawClaim

/-!
# Minimal word hypotheses for the energy, adjoint and translation laws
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

def BasicInputs : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    let W := Submodule.span ℂ (Set.range E)
    T.U.SpectrumIn forwardCone → LocalCore.Total T.U W → Core T W →
    FiniteBound E K → AtomicTime E K → StarData K → MoveData E K →
    ∃! F : OperatorField T, let S := withField T F
    Reads E K F ∧ Bound S ∧ WeakStar S W ∧ WeakMove S W

def BasicLaws : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (K : Kernel T I),
    let W := Submodule.span ℂ (Set.range E)
    T.U.SpectrumIn forwardCone → LocalCore.Total T.U W → Core T W →
    FiniteBound E K → AtomicTime E K → StarData K → MoveData E K →
    ∃! F : OperatorField T, let S := withField T F
    Reads E K F ∧ Bound S ∧ Adjoints S ∧ Translations S ∧ Regular S W ∧
      Commutator S ∧ EnergyBound S

#print axioms FieldReconstruction.BasicInputs
#print axioms FieldReconstruction.BasicLaws
end FieldReconstruction
