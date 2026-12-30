import ToVIInput

/-! Identification of the OS positive-time generating classes from scalar tests. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory EuclideanTotal
namespace OSInsertion

def PacketClaim : Prop :=
  ∀ {W : Type} {T : Theory} (A : W → T.H) (K : W → W → ℂ),
    (∀ a b, ⟪A a,A b⟫_ℂ = K a b) → Dense (Submodule.span ℂ (range A) : Set T.H) →
    ∀ (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H), Matches B P →
    ∀ b, Entries T P A K b →
    ∀ D, ChiralValues.Realizes B D → Packet B D (A b)

def ReflectionClaim : Prop :=
  ∀ {T : Theory} {L : Type} (R : OsReflection.Alphabet L) (h : List L → ℂ)
    (S : OsReflection.Space (OsReflection.Word R)),
    OsReflection.Realizes (OsReflection.kernel R h) S →
    letI := S.normed
    letI := S.inner
    ∀ (J : S.H ≃ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H), Matches B P →
    let A := fun w => J (OsReflection.vector S w)
    let K := OsReflection.kernel R h
    let G := insert (OsReflection.empty R) {b | Entries T P A K b}
    A (OsReflection.empty R) = (T.Ω : T.H) → Covers K G →
    Dense (Submodule.span ℂ (range A) : Set T.H) ∧
      Dense (Submodule.span ℂ (range (fun w : G => A w)) : Set T.H) ∧
      Reconstructed T (fun w : G => A w)

def CoreClaim : Prop :=
  ∀ {T : Theory} {L : Type} (R : OsReflection.Alphabet L) (h : List L → ℂ)
    (S : OsReflection.Space (OsReflection.Word R)),
    OsReflection.Realizes (OsReflection.kernel R h) S →
    letI := S.normed
    letI := S.inner
    ∀ (J : S.H ≃ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H), Matches B P →
    let A := fun w => J (OsReflection.vector S w)
    let K := OsReflection.kernel R h
    let G := insert (OsReflection.empty R) {b | Entries T P A K b}
    A (OsReflection.empty R) = (T.Ω : T.H) → Covers K G →
    LocalCore.Translations T → ZeroEstimate T →
    LocalCore.Total T.U T.localVectors ∧
    (∀ v k, ∀ ε > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v-w) : T.H)‖ < ε) ∧
    ((∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
      TopologicalSpace.SeparableSpace T.H)

#print axioms OSInsertion.PacketClaim
#print axioms OSInsertion.ReflectionClaim
#print axioms OSInsertion.CoreClaim
end OSInsertion
