import FdGapClaim

/-!
# Norm coverage in the scalar quotient, unique field reconstruction and cyclicity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction


def GapCoverClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (B : T.U.BorelCalculus)
    (C : ℝ≥0 → Word R → Word R) (h : List L → ℂ) (U : L → Prop)
    (S : Space (Word R)), OsReflection.Realizes (OsReflection.kernel R h) S →
    letI := S.normed
    letI := S.inner
    ∀ (Y : S.H ≃ₗᵢ[ℂ] T.H) (E : Word R → T.U.smooth) (J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] Word R → Word R → ℂ)
      (A : MatrixForm T) (F : OperatorField T),
    (∀ w, (E w : T.H) = Y (vector S w)) →
    Core T (Submodule.span ℂ (Set.range E)) → ShiftedWords B C E →
    Matches E (traceKernel J) A → SharpBound A → (∀ x, T.U.trans x T.Ω = T.Ω) →
    PlaneField E A F → Y (vector S (empty R)) = (T.Ω : T.H) →
    OrderedColumns (OsReflection.kernel R h) C J (empty R) {w | separated R U w} →
    OSInsertion.Covers (OsReflection.kernel R h) (ConeSet R h U) →
    LocalCore.Total T.U (withField T F).localVectors

def GapBuildClaim : Prop :=
  ∀ {T : Theory} {L : Type} {R : Alphabet L} (B : T.U.BorelCalculus) (M : Motion R)
    (C : ℝ≥0 → Word R → Word R) (h : List L → ℂ) (U : L → Prop)
    (S : Space (Word R)), OsReflection.Realizes (OsReflection.kernel R h) S →
    (∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) →
    letI := S.normed
    letI := S.inner
    ∀ (P : ℝ≥0 → S.H →L[ℂ] S.H) (Y : S.H ≃ₗᵢ[ℂ] T.H),
    (∀ t w, P t (vector S w) = vector S (C t w)) →
    (∀ t : ℝ≥0, 0 < t → ∀ v, Y (P t v) = B.read (heat t) (Y v)) →
    Y (vector S (empty R)) = (T.Ω : T.H) → (∀ x, T.U.trans x T.Ω = T.Ω) →
    T.U.SpectrumIn forwardCone →
    OSInsertion.Covers (OsReflection.kernel R h) (ConeSet R h U) →
    ∃ E : Word R → T.U.smooth, (∀ w, (E w : T.H) = Y (vector S w)) ∧
      Core T (Submodule.span ℂ (Set.range E)) ∧ ShiftedWords B C E ∧
      ∀ J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] Word R → Word R → ℂ,
      SpatialBound E J → SpatialStar J → SpatialMove E J →
      OrderedColumns (OsReflection.kernel R h) C J (empty R) {w | separated R U w} →
      ∃! A : MatrixForm T, Matches E (traceKernel J) A ∧ SharpBound A ∧
        ∃! F : OperatorField T, PlaneField E A F ∧
          LocalCore.Total T.U (withField T F).localVectors

#print axioms FieldReconstruction.GapCoverClaim
#print axioms FieldReconstruction.GapBuildClaim
end FieldReconstruction
