import XuGap.UniformPowers
import XuGap.IntegratedError

/-!
# A fixed shape remainder estimate tested on a bounded orbit

The test space may include the finite input tensor components.
Move the exterior tests to the reference direction before using
the pointwise power hypothesis. No continuous choice of rotation
over the whole sphere is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

open TopologicalSpace

def FixedShape (f : ℝ → UnitSphere₃ → ℂ) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (_ : UniformSpace E)
    (_ : IsUniformAddGroup E) (_ : BaireSpace E) (L : ℝ → E →L[ℂ] ℂ) (x : UnitSphere₃ → E),
    TestPowers L ∧ Bornology.IsVonNBounded ℂ (range x) ∧
      ∀ᶠ t in atTop, ∀ ω, f t ω = L t (x ω)

theorem FixedShape.power {f : ℝ → UnitSphere₃ → ℂ} (h : FixedShape f) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∀ ω, ‖f t ω‖ ≤ C * Real.exp (-δ*t) := by
  obtain ⟨E,ag,mo,un,ad,ba,L,x,hl,hx,e⟩ := h
  obtain ⟨C,δ,hd,r⟩ := TestPowers.uniform L hl hx
  refine ⟨C,δ,hd,?_⟩
  filter_upwards [r,e] with t ht he
  intro ω
  rw [he]
  exact ht _ (mem_range_self ω)

theorem FixedShape.integral {g : ℝ → UnitSphere₃ → ℂ} {r : ℝ → ℂ}
    (h : FixedShape (fun t ω => r t * g t ω)) (ρ : SphereLaw) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop,
      ‖r t‖ * (∫ ω, ‖g t ω‖ ∂ρ.μ) ≤ C * Real.exp (-δ*t) := by
  letI := ρ.prob
  obtain ⟨C,δ,hd,b⟩ := h.power
  refine ⟨C,δ,hd,?_⟩
  filter_upwards [b] with t ht
  rw [← integral_const_mul]
  have a : ∀ᵐ ω ∂ρ.μ, ‖‖r t‖ * ‖g t ω‖‖ ≤ C * Real.exp (-δ*t) :=
    Eventually.of_forall fun ω => by simpa only [norm_mul,norm_norm] using ht ω
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const a

#print axioms XuGap.FixedShape.power
#print axioms XuGap.FixedShape.integral

end XuGap
