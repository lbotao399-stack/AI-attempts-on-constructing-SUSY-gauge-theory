import ToVTInput

/-! Finite compact tests in place of both convergence hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues EuclideanTotal
namespace OSInsertion

def HeatFromTests : Prop :=
  ∀ {W : Type} {T : Theory} {n : ℕ} {P : ℝ → T.H →L[ℂ] T.H} {A : W → T.H}
    {V : Fin (n+1) → T.L} {x : Fin (n+1) → E4} {z : W → ℂ},
    RealTests T P A V x z → HeatTest T P A V x z

def FromTests : Prop :=
  ∀ {T : Theory} {L : Type} (P : ℝ → T.H →L[ℂ] T.H) (R : OsReflection.Alphabet L)
    (h : List L → ℂ) (A : OsReflection.Word R → T.H) (b : OsReflection.Word R),
    Tested T P R h A b → Direct T P R h A b

def WordTestsClaim : Prop :=
  ∀ {T : Theory} {L : Type} (R : OsReflection.Alphabet L) (h : List L → ℂ)
    (S : OsReflection.Space (OsReflection.Word R)),
    OsReflection.Realizes (OsReflection.kernel R h) S →
    letI := S.normed
    letI := S.inner
    ∀ (J : S.H ≃ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H), Matches B P →
    let A := fun w => J (OsReflection.vector S w)
    A (OsReflection.empty R) = (T.Ω : T.H) →
    Columns (OsReflection.kernel R h) (insert (OsReflection.empty R) {b | Tested T P R h A b}) →
    Dense (Submodule.span ℂ (range A) : Set T.H) ∧ EuclideanTotal.Reconstructed T A

def TestsClaim : Prop :=
  ∀ {T : Theory} {L : Type} (R : OsReflection.Alphabet L) (h : List L → ℂ)
    (S : OsReflection.Space (OsReflection.Word R)),
    OsReflection.Realizes (OsReflection.kernel R h) S →
    letI := S.normed
    letI := S.inner
    ∀ (J : S.H ≃ₗᵢ[ℂ] T.H) (B : T.U.BorelCalculus) (P : ℝ → T.H →L[ℂ] T.H), Matches B P →
    let A := fun w => J (OsReflection.vector S w)
    A (OsReflection.empty R) = (T.Ω : T.H) →
    Columns (OsReflection.kernel R h) (insert (OsReflection.empty R) {b | Tested T P R h A b}) →
    LocalCore.Translations T → ZeroEstimate T →
    LocalCore.Total T.U T.localVectors ∧
    (∀ v k, ∀ ε > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v-w) : T.H)‖ < ε) ∧
    ((∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
      TopologicalSpace.SeparableSpace T.H)

#print axioms OSInsertion.HeatFromTests
#print axioms OSInsertion.FromTests
#print axioms OSInsertion.WordTestsClaim
#print axioms OSInsertion.TestsClaim
end OSInsertion
