import XuGap.OriginalU05OSCompletedOperator851
open UniformSpace
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (T : NNReal → V →ₗ[ℂ] V) (hC : ∀ t x, ‖T t x‖ ≤ ‖x‖)
def originalU05OSCompletedSemigroup851 (t : NNReal) : Completion V →L[ℂ] Completion V :=
  originalU05OSCompletedOperator851 (T t) (hC t)
theorem originalU05OSCompletedSemigroup_coe851 (t : NNReal) (x : V) :
    originalU05OSCompletedSemigroup851 T hC t (x : Completion V) = (T t x : V) :=
  originalU05OSCompletedOperator_coe851 (T t) (hC t) x
theorem originalU05OSCompletedSemigroup_zero851 (h0 : T 0 = 1) :
    originalU05OSCompletedSemigroup851 T hC 0 = 1 := by
  ext x
  change originalU05OSCompletedSemigroup851 T hC 0 x = x
  refine Completion.ext' (originalU05OSCompletedSemigroup851 T hC 0).continuous continuous_id ?_ x
  intro a
  rw [originalU05OSCompletedSemigroup_coe851,h0]
  rfl
theorem originalU05OSCompletedSemigroup_add851
    (hA : ∀ t s x, T (t+s) x = T t (T s x)) (t s : NNReal) :
    originalU05OSCompletedSemigroup851 T hC (t+s) =
      (originalU05OSCompletedSemigroup851 T hC t)*(originalU05OSCompletedSemigroup851 T hC s) := by
  ext x
  change originalU05OSCompletedSemigroup851 T hC (t+s) x = originalU05OSCompletedSemigroup851 T hC t (originalU05OSCompletedSemigroup851 T hC s x)
  refine Completion.ext' (originalU05OSCompletedSemigroup851 T hC (t+s)).continuous ((originalU05OSCompletedSemigroup851 T hC t).continuous.comp (originalU05OSCompletedSemigroup851 T hC s).continuous) ?_ x
  intro a
  change originalU05OSCompletedSemigroup851 T hC (t+s) (a:Completion V) =
    originalU05OSCompletedSemigroup851 T hC t (originalU05OSCompletedSemigroup851 T hC s (a:Completion V))
  simp only [originalU05OSCompletedSemigroup_coe851,hA]
theorem originalU05OSCompletedSemigroup_symm851
    (hS : ∀ t x y, ⟪T t x,y⟫_ℂ = ⟪x,T t y⟫_ℂ) (t : NNReal) (x y : Completion V) :
    ⟪originalU05OSCompletedSemigroup851 T hC t x,y⟫_ℂ =
      ⟪x,originalU05OSCompletedSemigroup851 T hC t y⟫_ℂ := by
  refine Completion.induction_on₂ (p := fun x y => ⟪originalU05OSCompletedSemigroup851 T hC t x,y⟫_ℂ = ⟪x,originalU05OSCompletedSemigroup851 T hC t y⟫_ℂ) x y ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a b
    simp only [originalU05OSCompletedSemigroup_coe851,Completion.inner_coe,hS]
#print axioms originalU05OSCompletedSemigroup_coe851
#print axioms originalU05OSCompletedSemigroup_zero851
#print axioms originalU05OSCompletedSemigroup_add851
#print axioms originalU05OSCompletedSemigroup_symm851
end
end XuGap.NativeSchwartz
