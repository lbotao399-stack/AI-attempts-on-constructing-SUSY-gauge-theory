import FdClaim
import ChVSymbols

/-!
# Heat regularity and a common graph core without real-time invariance
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

def SemigroupStable (T : Theory) (B : T.U.BorelCalculus)
    (W : Submodule ℂ T.H) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ w ∈ W, B.read (heat t) w ∈ W

def PositiveCore (T : Theory) (W : Submodule ℂ T.H) : Prop :=
  LocalCore.Total T.U (W.comap T.U.smooth.subtype) ∧
    Core T (W.comap T.U.smooth.subtype)

def SmoothingClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus), ∀ t : ℝ, 0 < t →
    (∀ v : T.H, B.read (heat t) v ∈ T.U.smooth) ∧
    ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : T.H) (w : T.U.smooth),
      (w : T.H) = B.read (heat t) v → ‖(T.U.energy k w : T.H)‖ ≤ C * ‖v‖

def HeatCoreClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) (W : Submodule ℂ T.H),
    Dense (W : Set T.H) → SemigroupStable T B W → PositiveCore T W

def SpanCoreClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (E : I → T.H),
    Dense (Submodule.span ℂ (Set.range E) : Set T.H) →
    (∀ t : ℝ, 0 < t → ∀ i, B.read (heat t) (E i) ∈ Submodule.span ℂ (Set.range E)) →
    PositiveCore T (Submodule.span ℂ (Set.range E))

#print axioms FieldReconstruction.SemigroupStable
#print axioms FieldReconstruction.PositiveCore
#print axioms FieldReconstruction.SmoothingClaim
#print axioms FieldReconstruction.HeatCoreClaim
#print axioms FieldReconstruction.SpanCoreClaim
end FieldReconstruction
