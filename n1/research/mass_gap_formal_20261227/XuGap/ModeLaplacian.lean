import XuGap.ModeSymmetry

/-!
# A finite angular Poisson equation

Summing the squares of the infinitesimal rotations gives a strictly
positive operator after deleting the constant mode and changing sign.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable [Fintype α]

def AngleModes.energy : Module.End ℂ E := -∑ i, (A.D i).comp (A.D i)

omit [FiniteDimensional ℂ E] in
theorem AngleModes.positive (a : E) :
    ⟪A.energy a,a⟫_ℂ = ∑ i, (‖A.D i a‖^2:ℝ) := by
  have e (i) := A.skew i (A.D i a) a
  simp only [energy,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    inner_neg_left,sum_inner,e,Finset.sum_neg_distrib,neg_neg,
    inner_self_eq_norm_sq_to_K,Complex.ofReal_sum,Complex.ofReal_pow]
  rfl

omit [FiniteDimensional ℂ E] in
theorem AngleModes.energy_injective : Function.Injective A.energy := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have h := A.positive a
  rw [ha,inner_zero_left] at h
  have z : (∑ i, ‖A.D i a‖^2) = 0 := Complex.ofReal_injective (h.symm.trans Complex.ofReal_zero.symm)
  apply A.detect
  intro i
  have d := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖A.D j a‖)).mp z
    i (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp d)

def AngleModes.green : E ≃ₗ[ℂ] E :=
  (LinearEquiv.ofBijective A.energy
    ⟨A.energy_injective,LinearMap.surjective_of_injective A.energy_injective⟩).symm

theorem AngleModes.invert (a : E) : A.energy (A.green a) = a :=
  A.green.symm_apply_apply _

theorem AngleModes.poisson (a : E) :
    -(∑ i, A.val (A.D i (A.D i (A.green a)))) = A.val a := by
  have h := congrArg A.val (A.invert a)
  simpa only [energy,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_neg,map_sum]
    using h

#print axioms XuGap.AngleModes.positive
#print axioms XuGap.AngleModes.energy_injective
#print axioms XuGap.AngleModes.invert
#print axioms XuGap.AngleModes.poisson

end XuGap
