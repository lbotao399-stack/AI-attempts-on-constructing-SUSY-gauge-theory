import XuGap.FixedShape
import XuGap.PolynomialRows

/-!
# From a compact family of exterior tests to the integrated collision estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable {d m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open TopologicalSpace

theorem FixedShape.of_compact {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [BaireSpace E] [ContinuousSMul ℂ E]
    {L : ℝ → E →L[ℂ] ℂ} {f : ℝ → UnitSphere₃ → ℂ}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (u : Y → UnitSphere₃)
    (hu : Function.Surjective u) {x : Y → E} (hx : Continuous x)
    (h : TestPowers L) (e : ∀ᶠ t in atTop, ∀ a, f t (u a) = L t (x a)) :
    FixedShape f := by
  choose v hv using hu
  have a : range (x ∘ v) ⊆ range x := range_comp_subset_range _ _
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    L,x ∘ v,h,((isCompact_range hx).totallyBounded.isVonNBounded ℂ).subset a,?_⟩
  filter_upwards [e] with t ht
  intro ω
  exact (congrArg (f t) (hv ω).symm).trans (ht _)

variable {I : Type} (T : PolynomialRows V d m) (R : V →ₗ[ℂ] SlotSpace m)
    (P₀ : Separated I V) (A₀ : SiteData I V)

def PolynomialRows.errors (b : Bool) (v w : V) : Prop :=
  ∀ k, FixedShape fun t ω => SiteData.rate b t *
    (A₀.obs k (relativeSite t ω.val) v w - P₀.eval k (T.series t ω (R v) (R w)))

variable {T R P₀ A₀} {b : Bool} {v w : V}

theorem PolynomialRows.errors.power (h : T.errors R P₀ A₀ b v w) :
    SiteData.powerError P₀ A₀ (cartesianModes d) (T.table.extend R) b v w := by
  intro k
  have a := (h k).integral uniformAngle
  simp_rw [← T.observation R v w] at a
  exact a

#print axioms XuGap.FixedShape.of_compact
#print axioms XuGap.PolynomialRows.errors.power

end XuGap
