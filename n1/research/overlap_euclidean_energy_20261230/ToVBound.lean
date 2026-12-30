import ToVClaim

/-! Only the estimate without an output energy weight is needed for totality.
This is definitionally the field reconstruction bound. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory ChiralValues SectorValue
namespace EuclideanTotal

def ZeroEstimate (T : Theory) : Prop :=
  ∀ V, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.field V h v : T.H)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
      ‖(T.U.energy N v : T.H)‖

def BoundClaim : Prop :=
  ∀ {T : Theory}, LocalCore.Translations T → ZeroEstimate T →
    ∀ {I : Type} (E : I → T.H), Dense (Submodule.span ℂ (range E) : Set T.H) →
      Reconstructed T E → LocalCore.Total T.U T.localVectors

def WeakPointsClaim : Prop :=
  ∀ {T : Theory}, LocalCore.Translations T → ZeroEstimate T →
    ∀ (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth), Realizes B D →
    Dense (Submodule.span ℂ (pointSet B D) : Set T.H) → LocalCore.Total T.U T.localVectors

#print axioms EuclideanTotal.ZeroEstimate
#print axioms EuclideanTotal.BoundClaim
#print axioms EuclideanTotal.WeakPointsClaim
end EuclideanTotal
