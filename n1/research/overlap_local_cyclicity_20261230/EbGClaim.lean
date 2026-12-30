import EbTClaim
import FdContactData

/-! Adjacent-scale gluing on the actual positive-time word space.
Only the kernels at the strictly positive slab widths enter as data. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues OsReflection
open WordShift SlabTransfer SlabCoefficients SlabTrace
namespace SlabGluing
variable {T : Theory} {I : Type}

def Adjacent (C : ℝ≥0 → I → I) (A : ℕ → SpatialKernel T I) : Prop :=
  ∀ n V g j i, A (n+1) V g (C (step (n+1)) j) (C (step (n+1)) i) = A n V g j i

def Joins (C : ℝ≥0 → I → I) (A : ℕ → SpatialKernel T I) (J : SpatialKernel T I) : Prop :=
  ∀ n V g j i, J V g (C (step n) j) (C (step n) i) = A n V g j i

def Rates (B : T.U.BorelCalculus) (E : I → T.U.smooth) (G : I → I → ℂ)
    (A : ℕ → SpatialKernel T I) : Prop :=
  ∀ V, ∃ (d k j₀ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ g n,
    Identified B E G (A n V g) (D * gridMass d g) n k j₀

def Result (E : I → T.U.smooth) (G : I → I → ℂ) (P : tangent → I → I)
    (C : ℝ≥0 → I → I) (A : ℕ → SpatialKernel T I) : Prop :=
  ∃! J : SpatialKernel T I, Joins C A J ∧ GridCoefficients G C J ∧ RawThermal G C J ∧
    SpatialStar J ∧ GridTransport P J ∧ GridOperators E J

def GlueClaim : Prop :=
  ∀ {T : Theory} {I : Type} (C : ℝ≥0 → I → I) (A : ℕ → SpatialKernel T I), Retreat C →
    (∀ n, Function.Injective (C (step n))) →
    (Adjacent C A ↔ ∃! J, Joins C A J)

def PositiveClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {I : Type} (E : I → T.U.smooth)
    (G : I → I → ℂ) (P : tangent → I → I) (C : ℝ≥0 → I → I)
    (A : ℕ → SpatialKernel T I), T.U.SpectrumIn forwardCone →
    Dense (Submodule.span ℂ (Set.range (fun i => (E i : T.H))) : Set T.H) →
    ShiftedWords B C E → Retreat C → Gram E G →
    (∀ x : tangent, ∀ i, T.U.trans x (E i) = (E (P x i) : T.H)) →
    (∀ n, Function.Injective (C (step n))) →
    (∀ x t i, P x (C t i) = C t (P x i)) →
    Adjacent C A → Rates B E G A → (∀ n, SpatialStar (A n)) →
    (∀ n, GridTransport P (A n)) → Result E G P C A

def ReflectedClaim : Prop :=
  ∀ {T : Theory} (B : T.U.BorelCalculus) {L : Type} {R : Alphabet L} (M : Motion R)
    (P : tangent → Word R → Word R) (C : ℝ≥0 → Word R → Word R)
    (S : Space (Word R)) {h : List L → ℂ}, T.U.SpectrumIn forwardCone →
    OsReflection.Realizes (OsReflection.kernel R h) S → Moved M P C →
    letI := S.normed
    letI := S.inner
    ∀ U : S.H ≃ₗᵢ[ℂ] T.H,
    (∀ t : ℝ≥0, 0 < t → ∀ w, B.read (heat t) (U (vector S w)) = U (vector S (C t w))) →
    (∀ x : tangent, ∀ w, T.U.trans x (U (vector S w)) = U (vector S (P x w))) →
    ∃ E : Word R → T.U.smooth, (∀ i, (E i : T.H) = U (vector S i)) ∧
      Core T (Submodule.span ℂ (Set.range E)) ∧ ∀ A : ℕ → SpatialKernel T (Word R),
      Adjacent C A → Rates B E (OsReflection.kernel R h) A →
      (∀ n, SpatialStar (A n)) → (∀ n, GridTransport P (A n)) →
      Result E (OsReflection.kernel R h) P C A

#print axioms SlabGluing.Adjacent
#print axioms SlabGluing.Joins
#print axioms SlabGluing.Rates
#print axioms SlabGluing.Result
#print axioms SlabGluing.GlueClaim
#print axioms SlabGluing.PositiveClaim
#print axioms SlabGluing.ReflectedClaim
end SlabGluing
