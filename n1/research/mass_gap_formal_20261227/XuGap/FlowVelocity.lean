import XuGap.SphereFlows

/-!
# The velocity along a real sphere flow at every parameter value
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {α : Type} (G : SphereFlows α) (ρ : SphereLaw) (i : α) (h f y : AngleTest)

theorem SphereFlows.at_time (w : Momentum) (r : ℝ) :
    HasDerivAt (fun t => G.rot i t w) (G.speed i (G.rot i r w)) r := by
  have a : HasDerivAt (fun t : ℝ => t-r) 1 r := (hasDerivAt_id' r).sub_const r
  have h := G.deriv i (G.rot i r w)
  have b := h.scomp_of_eq r a (sub_self r).symm
  simp only [Function.comp_def,← G.law,sub_add_cancel,one_smul] at b
  exact b

theorem SphereFlows.observe {g : Momentum → ℂ} {K : UnitSphere₃ → Momentum →L[ℝ] ℂ}
    (hf : ∀ ω : UnitSphere₃, g ω.val = f ω)
    (hd : ∀ ω, HasFDerivAt g (K ω) ω.val) (ω : UnitSphere₃) (r : ℝ) :
    HasDerivAt (fun t => f (sphereTurn (G.rot i t) ω))
      (K (sphereTurn (G.rot i r) ω) (G.speed i (G.rot i r ω.val))) r := by
  have a := (hd (sphereTurn (G.rot i r) ω)).comp_hasDerivAt r (G.at_time i ω.val r)
  simp_rw [← hf]
  exact a

#print axioms XuGap.SphereFlows.at_time
#print axioms XuGap.SphereFlows.observe

end XuGap
