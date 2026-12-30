import FdLetterData

/-!
# Positive-energy field reconstruction for ordered Euclidean word probes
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

def LetterClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {L : Type} {R : Alphabet L} (M : Motion R)
    (P : tangent → Word R → Word R) (C : ℝ≥0 → Word R → Word R)
    (S : Space (Word R)) {h : List L → ℂ}, T.U.SpectrumIn forwardCone → Stable R →
    (∀ x w, h (OsReflection.translate M x w) = h w) →
    OsReflection.Realizes (OsReflection.kernel R h) S → Moved M P C →
    letI := S.normed
    letI := S.inner
    ∀ U : S.H ≃ₗᵢ[ℂ] T.H,
    (∀ t : ℝ≥0, 0 < t → ∀ w, B.read (heat t) (U (vector S w)) = U (vector S (C t w))) →
    (∀ x : tangent, ∀ w, T.U.trans x (U (vector S w)) = U (vector S (P x w))) →
    ∃ E : Word R → T.U.smooth, (∀ i, (E i : T.H) = U (vector S i)) ∧
      Core T (Submodule.span ℂ (Set.range E)) ∧
      ∀ D : Probes T L, Shrinking R D → ProbeFlip R D → ProbeShift M D →
        ContactLinear (wordProbes R h D) →
        ContactBound (OsReflection.kernel R h) C (wordProbes R h D) →
        ContactResult E (OsReflection.kernel R h) C P (wordProbes R h D)

#print axioms FieldReconstruction.LetterClaim
end FieldReconstruction
