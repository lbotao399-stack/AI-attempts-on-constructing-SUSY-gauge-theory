import FdTraceClaim

/-!
# Read a translated spatial slice directly from the word kernel
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

def SpatialRead : Prop :=
  ∀ {T : Theory} {I : Type} (E : I → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ) (A : MatrixForm T),
    Core T (Submodule.span ℂ (Set.range E)) → Matches E (traceKernel J) A → SharpBound A →
    ∀ (t : ℝ) (v w : T.U.smooth), ∃ x y : ℕ → I →₀ ℂ,
      Converges T (fun n => read E (x n)) (T.U.move (-clock t) v) ∧
      Converges T (fun n => read E (y n)) (T.U.move (-clock t) w) ∧
      ∀ V f, Tendsto (fun n => OsReflection.form (J V (spatialSlice t f)) (y n) (x n))
        atTop (𝓝 (realSlice A V f v w t))

#print axioms FieldReconstruction.SpatialRead
end FieldReconstruction
