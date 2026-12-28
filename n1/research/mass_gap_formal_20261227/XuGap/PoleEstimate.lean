import XuGap.PolePower

/-!
# From a fixed Euclidean pole to simultaneous angular error control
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
variable {T R P₀ A₀} {G : PoleOrbit R P₀ A₀ X} [CompactSpace X]
variable {v w : V} {b : Bool}

theorem PoleOrbit.powers.uniform (h : G.powers T b v w) (c : G.compatible T)
    (hs : G.testSpaces) : T.errors R P₀ A₀ b v w := by
  intro k
  obtain ⟨E,ag,mo,un,ad,sm,cm,ct,K,x,hx,he⟩ := hs k
  apply FixedShape.from_orbit (r := fun t y => T.remainder R P₀ A₀ (K.probe y) b t timePole)
    (G.finite v) (G.finite w) _ G.onto hx
  · filter_upwards [eventually_radial (A₀.pos k),eventually_radial K.pos] with t ht ht'
    intro a
    have hl := ht'.trans_le (K.support (x a))
    rw [he] at hl ⊢
    exact (T.remainder_apply R P₀ A₀ k b t _ v w).symm.trans
      (G.remainder c k a b t ht hl v w)
  exact fun a => ⟨_,h.reference K a,K.comparePole_apply T R b _ _⟩

#print axioms XuGap.PoleOrbit.powers.uniform

end XuGap
