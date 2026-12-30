import FdHeatClaim
import OsMotionClaim

/-!
# Graph cores from the positive words of the reflection quotient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
open scoped NNReal
open OsReflection
namespace FieldReconstruction
variable {T : Theory}

def WordCore (T : Theory) {I : Type} (E : I → T.H) : Prop :=
  Dense (Submodule.span ℂ (Set.range E) : Set T.H) ∧
  (∀ i, E i ∈ T.U.smooth) ∧
  PositiveCore T (Submodule.span ℂ (Set.range E)) ∧
  ∃ F : I → T.U.smooth, (∀ i, (F i : T.H) = E i) ∧
    LocalCore.Total T.U (Submodule.span ℂ (Set.range F)) ∧
    Core T (Submodule.span ℂ (Set.range F))

def RetreatClaim : Prop :=
  ∀ {L : Type} {R : Alphabet L} (M : Motion R)
    (C : ℝ≥0 → Word R → Word R),
    (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) →
    ∀ w : Word R, ∃ (t : ℝ≥0) (u : Word R), 0 < t ∧ C t u = w

def ThermalWordsClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {L : Type} {R : Alphabet L} (M : Motion R)
    (C : ℝ≥0 → Word R → Word R) (E : Word R → T.H),
    (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) →
    Dense (Submodule.span ℂ (Set.range E) : Set T.H) →
    (∀ t : ℝ≥0, 0 < t → ∀ w, B.read (heat t) (E w) = E (C t w)) →
    WordCore T E

def OsCoreClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {L : Type} {R : Alphabet L} (M : Motion R)
    (C : ℝ≥0 → Word R → Word R) (S : Space (Word R)) {h : List L → ℂ},
    OsReflection.Realizes (OsReflection.kernel R h) S →
    (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) →
    letI := S.normed
    letI := S.inner
    ∀ (P : ℝ≥0 → S.H →L[ℂ] S.H) (J : S.H ≃ₗᵢ[ℂ] T.H),
    (∀ t w, P t (vector S w) = vector S (C t w)) →
    (∀ t : ℝ≥0, 0 < t → ∀ v, J (P t v) = B.read (heat t) (J v)) →
    WordCore T (fun w => J (vector S w))

#print axioms FieldReconstruction.WordCore
#print axioms FieldReconstruction.RetreatClaim
#print axioms FieldReconstruction.ThermalWordsClaim
#print axioms FieldReconstruction.OsCoreClaim
end FieldReconstruction
