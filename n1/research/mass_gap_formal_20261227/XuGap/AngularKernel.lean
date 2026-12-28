import XuGap.AngleModes

/-!
# Continuous dual vectors for a finite-dimensional space of angular functions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : E →ₗ[ℂ] AngleTest)

def angleKernel (ω : UnitSphere₃) : E :=
  ∑ j, conj (L (stdOrthonormalBasis ℂ E j) ω) • stdOrthonormalBasis ℂ E j

theorem angleKernel_continuous : Continuous (angleKernel L) := by
  unfold angleKernel
  refine continuous_finset_sum _ fun j _ => ?_
  exact (Complex.continuous_conj.comp (L (stdOrthonormalBasis ℂ E j)).continuous).smul continuous_const

theorem angleKernel_dual (f : E) (ω : UnitSphere₃) :
    ⟪angleKernel L ω,f⟫_ℂ = L f ω := by
  have h := congrArg (fun v => L v ω) ((stdOrthonormalBasis ℂ E).sum_repr' f)
  simp only [map_sum,ContinuousMap.sum_apply,map_smul,ContinuousMap.smul_apply,smul_eq_mul] at h
  rw [angleKernel,sum_inner]
  simpa only [inner_smul_left,starRingEnd_self_apply,mul_comm] using h

#print axioms XuGap.angleKernel_continuous
#print axioms XuGap.angleKernel_dual

end XuGap
