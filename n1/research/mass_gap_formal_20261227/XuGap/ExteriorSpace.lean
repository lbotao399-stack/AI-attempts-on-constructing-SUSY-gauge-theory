import XuGap.PoleDifference

/-!
# A fixed-support Euclidean test space

Continuity in exterior tests is asked for the two observations separately,
at each noncolliding reference configuration. No uniform bound is asked as
the two sites approach each other.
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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]

structure ExteriorSpace (P₀ : Separated I V) (A₀ : SiteData I V) (E : Type)
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] where
  radius : ℝ
  pos : 0 < radius
  probe : E → I
  support : ∀ y, radius ≤ A₀.radius (probe y)
  one : V → E →L[ℂ] ℂ
  two : ℝ → V → V → E →L[ℂ] ℂ
  single : ∀ v y, P₀.eval (probe y) v = one v y
  pair : ∀ t, Real.exp (-t)/2 < radius → ∀ v w y,
    A₀.obs (probe y) (relativeSite t timePole.val) v w = two t v w y

variable {P₀ A₀} (K : ExteriorSpace P₀ A₀ E)

def ExteriorSpace.comparePole (b : Bool) (v w : V) (t : ℝ) : E →L[ℂ] ℂ :=
  SiteData.rate b t • (K.two t v w - K.one (T.series t timePole (R v) (R w)))

theorem ExteriorSpace.comparePole_apply (b : Bool) (v w : V) :
    ∀ᶠ t in atTop, ∀ y,
      T.remainder R P₀ A₀ (K.probe y) b t timePole v w = K.comparePole T R b v w t y := by
  filter_upwards [eventually_radial K.pos] with t ht
  intro y
  rw [PolynomialRows.remainder_apply,K.pair t ht,K.single]
  rfl

#print axioms XuGap.ExteriorSpace.comparePole_apply

end XuGap
