import FdContactData

/-!
# Construct the spatial kernel, sharp form and real-time operators from scalar probes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift SlabTransfer OsReflection SlabCoefficients
namespace FieldReconstruction
variable {T : Theory} {I : Type}

def ContactLimitClaim : Prop :=
  ∀ {T : Theory} {I : Type} (G : I → I → ℂ) (C : ℝ≥0 → I → I)
    (P : tangent → I → I) (Q : Contacts T I), Retreat C → ContactBound G C Q →
    ContactLinear Q → ContactStar Q → ContactMove P Q →
    ∃! J : SpatialKernel T I, ContactReads Q J ∧ GridCoefficients G C J ∧
      SpatialStar J ∧ GridTransport P J

def CoefficientGridClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (G : I → I → ℂ) (C : ℝ≥0 → I → I)
    (E : I → T.U.smooth) (J : SpatialKernel T I), ShiftedWords B C E →
    SlabCoefficients.Gram E G → GridCoefficients G C J →
    RawThermal G C J ∧ GridThermal C E J

def ContactResult (E : I → T.U.smooth) (G : I → I → ℂ) (C : ℝ≥0 → I → I)
    (P : tangent → I → I) (Q : Contacts T I) : Prop :=
  ∃! J : SpatialKernel T I, ContactReads Q J ∧ GridCoefficients G C J ∧
    RawThermal G C J ∧ SpatialStar J ∧ GridTransport P J ∧ GridOperators E J

def ContactClaim : Prop :=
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
      Core T (Submodule.span ℂ (Set.range E)) ∧
      ∀ Q : Contacts T (Word R), ContactBound (OsReflection.kernel R h) C Q →
        ContactLinear Q → ContactStar Q → ContactMove P Q →
        ContactResult E (OsReflection.kernel R h) C P Q

#print axioms FieldReconstruction.ContactLimitClaim
#print axioms FieldReconstruction.CoefficientGridClaim
#print axioms FieldReconstruction.ContactResult
#print axioms FieldReconstruction.ContactClaim
end FieldReconstruction
