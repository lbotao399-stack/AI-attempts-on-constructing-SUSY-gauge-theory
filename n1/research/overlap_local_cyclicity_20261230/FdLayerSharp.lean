import FdLayerClaim
import ToVAZero

/-!
# Orthogonality follows from the real-time field on compact tests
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
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I} {K : I → I → ℂ}
variable {τ : ℝ} {f : Test} {u i b e : I} {D : Set I}

theorem orthogonal_test (B : T.U.BorelCalculus) (a : ∀ x, T.U.trans x T.Ω = T.Ω)
    (q : TraceZero A) (d : SharpBound A) (p : PlaneField E A F) : OrthogonalTest B A F := by
  refine ⟨?_,fun _ h => SharpCyclic.orth_dense B a p h⟩
  intro Z g v w s t hs ht hv hw u z eu ez
  have e₁ : u = warm B hs v := Subtype.ext eu
  have e₂ : z = warm B ht w := Subtype.ext ez
  rw [e₁,e₂]
  exact SharpCyclic.trace_zero a q d p Z g _ _
    (EuclideanTotal.symbol_mem (SharpCyclic.translates a p) B (heat_bdd hs.le) hv)
    (SharpCyclic.heat_orth B a p ht hw)

#print axioms FieldReconstruction.orthogonal_test
end FieldReconstruction
