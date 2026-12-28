import XuGap.ExteriorSpace

/-!
# Real rotations of fields and exterior observations

A compact family of lifts suffices. It need not be a continuous section
of the rotation group over the sphere.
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

structure PoleOrbit (R : V →ₗ[ℂ] SlotSpace m) (P₀ : Separated I V) (A₀ : SiteData I V)
    (X : Type) [TopologicalSpace X] where
  turn : X → Momentum ≃ₗᵢ[ℝ] Momentum
  onto : Function.Surjective fun a => sphereTurn (turn a) timePole
  spin : X → V ≃ₗ[ℂ] V
  finite : ∀ v, FiniteOrbit fun a => (spin a).symm v
  slots : X → Module.End ℂ (SlotSpace m)
  read : ∀ a v, R (spin a v) = slots a (R v)
  pull : I → X → I
  one : ∀ k a v, P₀.eval k (spin a v) = P₀.eval (pull k a) v
  two : ∀ k a t, Real.exp (-t)/2 < A₀.radius k → Real.exp (-t)/2 < A₀.radius (pull k a) →
    ∀ v w, A₀.obs k (relativeSite t (turn a timePole.val)) (spin a v) (spin a w) =
      A₀.obs (pull k a) (relativeSite t timePole.val) v w

variable {T R P₀ A₀} (G : PoleOrbit R P₀ A₀ X)

def PoleOrbit.compatible (T : PolynomialRows V d m) :=
  ∀ a, T.respects (G.turn a) (G.spin a).toLinearMap (G.slots a)

theorem PoleOrbit.remainder (c : G.compatible T) (k : I) (a : X) (b : Bool) (t : ℝ)
    (ht : Real.exp (-t)/2 < A₀.radius k) (ha : Real.exp (-t)/2 < A₀.radius (G.pull k a))
    (v w : V) : T.remainder R P₀ A₀ k b t (sphereTurn (G.turn a) timePole) v w =
      T.remainder R P₀ A₀ (G.pull k a) b t timePole ((G.spin a).symm v) ((G.spin a).symm w) := by
  obtain ⟨v,rfl⟩ := (G.spin a).surjective v
  obtain ⟨w,rfl⟩ := (G.spin a).surjective w
  rw [PolynomialRows.remainder_apply,PolynomialRows.remainder_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,G.read,G.read,
    ← (c a).series,LinearEquiv.coe_coe,G.one]
  rw [show (sphereTurn (G.turn a) timePole).val = G.turn a timePole.val from rfl,
    G.two k a t ht ha]

#print axioms XuGap.PoleOrbit.remainder

end XuGap
