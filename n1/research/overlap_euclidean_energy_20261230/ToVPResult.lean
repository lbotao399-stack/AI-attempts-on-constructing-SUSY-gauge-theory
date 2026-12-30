import ToVPClaim

/-! The real-time conclusion with finite scalar profile equations as input. -/
noncomputable section
open Set
open GoT GoT.Theory EuclideanTotal
namespace OSInsertion

def ProfilesClaim : Prop :=
  ∀ {T : Theory} {L : Type} (R : OsReflection.Alphabet L) (h : List L → ℂ)
    (S : OsReflection.Space (OsReflection.Word R)),
    OsReflection.Realizes (OsReflection.kernel R h) S →
    letI := S.normed
    letI := S.inner
    ∀ (J : S.H ≃ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H), Matches B P →
    let A := fun w => J (OsReflection.vector S w)
    A (OsReflection.empty R) = (T.Ω : T.H) →
    Columns (OsReflection.kernel R h) (insert (OsReflection.empty R) {b | Direct T P R h A b}) →
    LocalCore.Translations T → ZeroEstimate T →
    LocalCore.Total T.U T.localVectors ∧
    (∀ v k, ∀ ε > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v-w) : T.H)‖ < ε) ∧
    ((∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
      TopologicalSpace.SeparableSpace T.H)

#print axioms OSInsertion.ProfilesClaim
end OSInsertion
