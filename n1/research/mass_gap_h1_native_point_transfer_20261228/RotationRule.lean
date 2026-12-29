import D4Bridge.FiniteAverage

/-! Use one positive quadrature rule for the whole orbit action. Its nodes do not depend on the inserted vector, probes or scale. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {G E T X : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [AddCommGroup X] [Module ℂ X]
    (R : NeutralRing G E T X)

def fixedFields : Submodule ℂ E where
  carrier := {x | ∀ g, R.act g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {x y} hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun c x hx g => by rw [map_smul,hx g]

structure RotationRule where
  n : ℕ
  bound : n ≤ Module.finrank ℝ (E →L[ℂ] E) + 1
  nodes : Fin n → G
  weights : Fin n → ℝ
  positive : ∀ i, 0 < weights i
  mass : ∑ i, weights i = 1
  exactMean : ∀ x, ∑ i, weights i • R.act (nodes i) x = R.average x

theorem rotation_rule [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]
    (hc : ∀ x, Continuous (fun g => R.act g x)) : Nonempty (RotationRule R) := by
  letI := R.probability
  let T₁ : G → E →L[ℂ] E := fun g => LinearMap.toContinuousLinearMap (R.act g)
  have ht : Continuous T₁ := continuous_clm_apply.mpr hc
  have hi : Integrable T₁ R.μ :=
    ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  letI : FiniteDimensional ℝ (E →L[ℂ] E) := FiniteDimensional.trans ℝ ℂ _
  obtain ⟨n,hn,a,w,hw,hm,he⟩ := finite_integral ht hi
  refine ⟨⟨n,hn,a,w,hw,hm,fun x => ?_⟩⟩
  have hh := congrArg (fun L : E →L[ℂ] E => L x) he
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.integral_apply hi] at hh
  exact hh

#print axioms XuGap.NativeSchwartz.fixedFields
#print axioms XuGap.NativeSchwartz.RotationRule
#print axioms XuGap.NativeSchwartz.rotation_rule
end XuGap.NativeSchwartz
