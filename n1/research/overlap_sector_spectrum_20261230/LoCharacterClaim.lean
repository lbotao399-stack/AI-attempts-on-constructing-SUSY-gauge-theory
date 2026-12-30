import LoTwiceClaim

/-!
# Scalar and analytic conditions characterize the same Euclidean input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzRaw
namespace LorentzScalar

structure SmoothCore {T : Theory} {W : Type} (P : Words T W) (D : Set W) : Prop where
  total : Dense ((Submodule.span ℂ (P.val '' D)) : Set T.H)
  positive (w : W) : w ∈ D → Positive P w
  local_turn (w : W) : w ∈ D → ∀ᶠ s : ℝ in 𝓝 0, P.turn s w ∈ D
  smooth (w : W) : w ∈ D → Twice P w
  test (u w : W) : u ∈ D → w ∈ D → Match P u w

def Criterion : Prop :=
  ∀ {T : Theory} {W : Type} {K : ℝ → T.H →L[ℂ] T.H} {P : Words T W},
    Motions P → Functional P K →
      (Total P ↔ ∃ D : Set W, Core P D) ∧ (Total P ↔ ∃ D : Set W, SmoothCore P D)

#print axioms LorentzScalar.SmoothCore
#print axioms LorentzScalar.Criterion
end LorentzScalar
