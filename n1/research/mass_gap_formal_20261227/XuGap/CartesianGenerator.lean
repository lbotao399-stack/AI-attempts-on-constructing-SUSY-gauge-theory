import XuGap.CartesianSlope
import XuGap.CartesianStable

/-!
# Infinitesimal rotations of the centered finite polynomial space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

variable {d m : ℕ} {f g : AngleTest}

variable {α : Type} (G : SphereFlows α) (i : α)

variable (ρ : SphereLaw)

theorem centeredAngles_deriv (hf : f ∈ centeredAngles ρ d) :
    deriv (fun t => anglePull (G.rot i t) f) 0 ∈ centeredAngles ρ d := by
  haveI := centeredAngles_finite ρ d
  have a := (cartesianSpan_diff G i hf.1).hasDerivAt.tendsto_slope_zero
  apply (centeredAngles ρ d).closed_of_finiteDimensional.mem_of_tendsto a
  exact Eventually.of_forall fun t => (centeredAngles ρ d).smul_of_tower_mem _
    ((centeredAngles ρ d).sub_mem (centeredAngles_stable _ ρ hf) (centeredAngles_stable _ ρ hf))

def centeredDeriv (d : ℕ) : Module.End ℂ (centeredAngles ρ d) where
  toFun f := ⟨_,centeredAngles_deriv G i ρ f.property⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Submodule.coe_add,map_add]
    exact deriv_add (cartesianSpan_diff G i a.property.1) (cartesianSpan_diff G i b.property.1)
  map_smul' c a := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply]
    exact deriv_const_smul c (cartesianSpan_diff G i a.property.1)

theorem anglePull_law (t u : ℝ) (f : AngleTest) :
    anglePull (G.rot i t) (anglePull (G.rot i u) f) = anglePull (G.rot i (u+t)) f := by
  apply ContinuousMap.ext
  intro ω
  rw [anglePull_eval,anglePull_eval,anglePull_eval]
  exact congrArg f (Subtype.ext (G.law i u t _).symm)

theorem centeredDeriv_slope (f : centeredAngles ρ d) (t : ℝ) :
    HasDerivAt (fun u => anglePull (G.rot i u) f.val)
      (anglePull (G.rot i t) (centeredDeriv G i ρ d f).val) t := by
  have e : HasDerivAt (fun u => anglePull (G.rot i u) f.val)
      (centeredDeriv G i ρ d f).val 0 := (cartesianSpan_diff G i f.property.1).hasDerivAt
  have b := ((anglePull (G.rot i t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 e
  change HasDerivAt (fun u => anglePull (G.rot i t) (anglePull (G.rot i u) f.val))
    (anglePull (G.rot i t) (centeredDeriv G i ρ d f).val) 0 at b
  rw [hasDerivAt_iff_tendsto_slope_zero] at b ⊢
  simpa only [Function.comp_apply,ContinuousLinearMap.coe_restrictScalars,anglePull_law,
    add_comm t,zero_add] using b

#print axioms XuGap.centeredAngles_deriv
#print axioms XuGap.anglePull_law
#print axioms XuGap.centeredDeriv_slope

end XuGap
