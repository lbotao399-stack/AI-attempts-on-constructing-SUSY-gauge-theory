import XuGap.CartesianTable
import XuGap.ModeDegree

/-!
# Any angular polynomial splits into the mean and the constructed modes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable (d : ℕ)

theorem cartesianTable_order : (cartesianTable d).order ≤ d := by
  apply Finset.sup_le
  intro i _
  exact Nat.le_of_lt_succ (angleList d i).1.isLt

theorem cartesianModes_complete (f : AngleTest) (hf : f ∈ cartesianSpan d) :
    ∃ g : AngularHilbert d, ∀ ω,
      f ω = (∫ x, f x ∂angularProbability) + ⟪(cartesianModes d).eval ω,g⟫_ℂ := by
  let c := uniformAngle.moment 1 f
  have hc : c = ∫ x, f x ∂angularProbability := uniformAngle.average f
  have h : f - c • 1 ∈ LinearMap.range (cartesianModes d).val := by
    rw [cartesianModes_range]
    refine ⟨Submodule.sub_mem _ hf (Submodule.smul_mem _ _ (cartesianSpan_reads _).one),
      LinearMap.mem_ker.mpr ?_⟩
    have a : uniformAngle.moment 1 1 = 1 := by
      rw [uniformAngle.average]
      change (∫ _ : UnitSphere₃, (1:ℂ) ∂angularProbability) = 1
      letI := angularProbability_prob
      simp
    rw [map_sub,map_smul,a,smul_eq_mul,mul_one]
    exact sub_self _
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun ω => ?_⟩
  rw [(cartesianModes d).dual,hg,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,smul_eq_mul,mul_one,hc]
  ring

#print axioms XuGap.cartesianTable_order
#print axioms XuGap.cartesianModes_complete

end XuGap
