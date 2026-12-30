import OsFactor

/-!
# Extending a norm-preserving group action from a dense quotient presentation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H V G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [AddCommGroup V] [Module ℂ V] [Group G]

theorem extend_representation (q : V →ₗ[ℂ] H) (d : DenseRange q)
    (ρ : G →* Module.End ℂ V) (n : ∀ g v, ‖q (ρ g v)‖ = ‖q v‖) :
    ∃ W : G →* (H ≃ₗᵢ[ℂ] H), ∀ g v, W g (q v) = q (ρ g v) := by
  choose B _ e using fun g => extend q (q.comp (ρ g)) d (fun v => (n g v).le)
  have j (g v) : B g (q v) = q (ρ g v) := e g v
  have z (v : H) : B 1 v = v := by
    refine d.induction_on (p := fun x => B 1 x = x) v
      (isClosed_eq (B 1).continuous continuous_id) ?_
    intro u
    rw [j,map_one,Module.End.one_apply]
  have a (g h : G) (v : H) : B (g*h) v = B g (B h v) := by
    refine d.induction_on (p := fun x => B (g*h) x = B g (B h x)) v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u
    rw [j,j,j,map_mul,Module.End.mul_apply]
  have m (g v) : ‖B g v‖ = ‖v‖ := by
    refine d.induction_on (p := fun x => ‖B g x‖ = ‖x‖) v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u
    rw [j,n]
  let i g : H →ₗᵢ[ℂ] H := ⟨(B g).toLinearMap,m g⟩
  have sur (g : G) : Function.Surjective (i g) := by
    intro v
    refine ⟨B g⁻¹ v,?_⟩
    change B g (B g⁻¹ v) = v
    rw [← a,mul_inv_cancel,z]
  let W g := LinearIsometryEquiv.ofSurjective (i g) (sur g)
  have y : W 1 = 1 := LinearIsometryEquiv.ext z
  have p (g h) : W (g*h) = W g * W h := LinearIsometryEquiv.ext (a g h)
  exact ⟨⟨⟨W,y⟩,p⟩,j⟩

#print axioms OsReflection.extend_representation
end OsReflection
