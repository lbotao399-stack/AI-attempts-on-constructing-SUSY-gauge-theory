import FdSlabClaim

/-!
# From the Euclidean Gram matrix and the positive-time motion to a unique field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection
namespace FieldReconstruction
variable {T : Theory}

def SlabOsClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {L : Type} {R : Alphabet L} (M : Motion R)
    (P : tangent → Word R → Word R) (C : ℝ≥0 → Word R → Word R)
    (S : Space (Word R)) {h : List L → ℂ}, T.U.SpectrumIn forwardCone →
    OsReflection.Realizes (OsReflection.kernel R h) S →
    (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) →
    letI := S.normed
    letI := S.inner
    ∀ U : S.H ≃ₗᵢ[ℂ] T.H,
    (∀ t : ℝ≥0, 0 < t → ∀ w, B.read (heat t) (U (vector S w)) = U (vector S (C t w))) →
    (∀ x : tangent, ∀ w, T.U.trans x (U (vector S w)) = U (vector S (P x w))) →
    ∃ E : Word R → T.U.smooth, (∀ i, (E i : T.H) = U (vector S i)) ∧
      Core T (Submodule.span ℂ (Set.range E)) ∧ ShiftedWords B C E ∧
      (∀ x, SlabTransfer.size E x = gramSize (OsReflection.kernel R h) x) ∧
      ∀ J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] Word R → Word R → ℂ,
        RawThermal (OsReflection.kernel R h) C J → SpatialStar J →
        GridTransport P J → GridOperators E J

#print axioms FieldReconstruction.SlabOsClaim
end FieldReconstruction
