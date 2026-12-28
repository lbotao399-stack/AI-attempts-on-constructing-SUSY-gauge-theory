import XuGap.TurnMoment

/-!
# Coupling harmonic modes to one Cartesian velocity

Write each vector moment as a sum of linear couplings. This also
gives continuity of the shift map on the finite harmonic space.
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

def AngleModes.velocityTest (i : α) (j : Fin 4) : E →ₗ[ℂ] AngleTest where
  toFun f := G.probe (A.val f) i j 0
  map_add' f g := by simp [SphereFlows.probe,add_mul,smul_add]
  map_smul' c f := by
    simp only [SphereFlows.probe,map_smul,smul_mul_assoc,RingHom.id_apply,smul_comm _ c]

def AngleModes.couple (i : α) (j : Fin 4) := A.project.comp (A.velocityTest i j)

def AngleModes.shiftMap (j : Fin 4) : E →ₗ[ℂ] ℂ × E :=
  ∑ i, (A.couple i j).comp ((A.D i).comp A.green.toLinearMap)

theorem AngleModes.shift_apply (j : Fin 4) (f : E) :
    A.shiftMap j f = ∑ i, A.couple i j (A.D i (A.green f)) := by
  simp only [shiftMap,LinearMap.sum_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]

theorem AngleModes.shift_eq (j : Fin 4) (f : E) : A.shift f j = A.shiftMap j f := by
  rw [A.shift_apply]
  rfl

#print axioms XuGap.AngleModes.shift_apply
#print axioms XuGap.AngleModes.shift_eq

end XuGap
