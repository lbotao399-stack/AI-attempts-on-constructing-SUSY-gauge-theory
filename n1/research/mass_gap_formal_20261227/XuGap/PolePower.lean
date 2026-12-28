import XuGap.PoleOrbit

/-!
# The ordinary short-distance test at a single Euclidean shape

Each estimate is made with one fixed rotation of the ordered inputs,
one fixed exterior test and one fixed separation direction. In particular
there is no a priori common exponent over the rotation family.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open TopologicalSpace
open scoped Uniformity
variable {I V : Type} [AddCommGroup V] [Module ℂ V]
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite

variable {m d : ℕ} (T : PolynomialRows V d m) (R : V →ₗ[ℂ] SlotSpace m)
    (P₀ : Separated I V) (A₀ : SiteData I V)
variable {X : Type} [TopologicalSpace X]
variable {T R P₀ A₀} (G : PoleOrbit R P₀ A₀ X)

def PoleOrbit.testSpaces : Prop :=
  ∀ k : I, ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (_ : UniformSpace E)
    (_ : IsUniformAddGroup E) (_ : ContinuousSMul ℂ E) (_ : CompleteSpace E)
    (_ : (𝓤 E).IsCountablyGenerated) (K : ExteriorSpace P₀ A₀ E) (x : X → E),
      Continuous x ∧ ∀ a, K.probe (x a) = G.pull k a

def PoleOrbit.powers (T : PolynomialRows V d m) (b : Bool) (v w : V) : Prop :=
  ∀ (a : X) (k : I), ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
    ‖SiteData.rate b t *
     (A₀.obs k (relativeSite t timePole.val) ((G.spin a).symm v) ((G.spin a).symm w) -
       P₀.eval k (T.series t timePole (R ((G.spin a).symm v)) (R ((G.spin a).symm w))))‖ ≤
      C * Real.exp (-δ*t)

variable {G} {v w : V} {b : Bool}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]

theorem PoleOrbit.powers.reference (h : G.powers T b v w) (K : ExteriorSpace P₀ A₀ E)
    (a : X) : TestPowers (K.comparePole T R b ((G.spin a).symm v) ((G.spin a).symm w)) := by
  intro y
  obtain ⟨C,δ,hd,he⟩ := h a (K.probe y)
  refine ⟨C,δ,hd,?_⟩
  filter_upwards [he,K.comparePole_apply T R b ((G.spin a).symm v) ((G.spin a).symm w)]
    with t ht ht'
  rw [← ht',PolynomialRows.remainder_apply]
  exact ht

#print axioms XuGap.PoleOrbit.powers.reference

end XuGap
