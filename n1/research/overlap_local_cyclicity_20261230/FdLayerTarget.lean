import FdLayerClaim

/-!
# Membership and cyclicity from ordered columns and the spacetime field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction


def RawOrderedClaim : Prop :=
  ∀ {T : Theory} {I : Type} (B : T.U.BorelCalculus) (C : ℝ≥0 → I → I) (E : I → T.U.smooth)
    (K : I → I → ℂ) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) (A : MatrixForm T) (F : OperatorField T),
    Core T (Submodule.span ℂ (Set.range E)) → ShiftedWords B C E →
    (∀ i b, ⟪(E i : T.H),(E b : T.H)⟫_ℂ = K i b) →
    Matches E (traceKernel J) A → TraceZero A → SharpBound A → (∀ x, T.U.trans x T.Ω = T.Ω) →
    PlaneField E A F →
    ∀ e D, (E e : T.H) = T.Ω → OrderedColumns K C J e D →
    ∀ b ∈ D, (E b : T.H) ∈ SharpCyclic.hull (withField T F)

def OrderedTotalClaim : Prop :=
  ∀ {T : Theory} {I : Type} (B : T.U.BorelCalculus) (C : ℝ≥0 → I → I) (E : I → T.U.smooth)
    (K : I → I → ℂ) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) (A : MatrixForm T) (F : OperatorField T),
    Core T (Submodule.span ℂ (Set.range E)) → ShiftedWords B C E →
    (∀ i b, ⟪(E i : T.H),(E b : T.H)⟫_ℂ = K i b) →
    Matches E (traceKernel J) A → TraceZero A → SharpBound A → (∀ x, T.U.trans x T.Ω = T.Ω) →
    PlaneField E A F →
    ∀ e D, (E e : T.H) = T.Ω → OrderedColumns K C J e D →
    (∀ b, (fun a => K a b) ∈ Submodule.span ℂ ((fun c a => K a c) '' D)) →
    LocalCore.Total T.U (withField T F).localVectors

#print axioms FieldReconstruction.RawOrderedClaim
#print axioms FieldReconstruction.OrderedTotalClaim
end FieldReconstruction
