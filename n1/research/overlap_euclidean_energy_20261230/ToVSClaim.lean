import ToVBound

/-! Separability and graph approximation at zero output energy order. -/
noncomputable section
open Set TopologicalSpace
open GoT GoT.Theory
namespace EuclideanTotal

def SmallClaim : Prop :=
  ∀ {T : Theory}, LocalCore.Translations T → ZeroEstimate T → LocalCore.Total T.U T.localVectors →
    (∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
    SeparableSpace T.H

def SmallConsequences : Prop :=
  ∀ {T : Theory}, LocalCore.Translations T → ZeroEstimate T →
    ∀ {I : Type} (E : I → T.H), Dense (Submodule.span ℂ (range E) : Set T.H) →
      Reconstructed T E →
      LocalCore.Total T.U T.localVectors ∧
      (∀ v k, ∀ ε > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v-w) : T.H)‖ < ε) ∧
      ((∀ n, FiniteDimensional ℂ (T.dim n)) → (∀ V, ∃ n, V ∈ T.dim n) →
        SeparableSpace T.H)

#print axioms EuclideanTotal.SmallClaim
#print axioms EuclideanTotal.SmallConsequences
end EuclideanTotal
