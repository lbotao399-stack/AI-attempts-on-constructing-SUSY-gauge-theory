import D4Bridge.ProjectAverage

/-! Individual rotated observations imply the weighted checks, without an interchange of a limit and an integral over the group. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {G E T X : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [AddCommGroup X] [Module ℂ X]
    (R : NeutralRing G E T X)
variable {I J : Type} [FiniteDimensional ℂ T]
    {P : Separated I E} {Q : Separated J T} (S : RotationRule R)
    (M : MovingProbes P (atTop : Filter ℝ)) (N : MovingProbes Q (atTop : Filter ℝ))

theorem aggregate_checks {move : J → I} {a : Fin S.n → I → ℝ → ℂ}
    {u : Fin S.n → ℝ → E} {D : ℝ → E} (h : rotationChecks R S M N move a u D) :
    projectedChecks R S M N move (fun i t => ∑ g, S.coeff g * a g i t)
      (rotationMean S.coeff u) D := by
  obtain ⟨hu,hv,hw,hc⟩ := h
  refine ⟨?_,?_,hw,?_⟩
  · intro i hi
    have e := tendsto_finset_sum Finset.univ fun g _ => (hu g i hi).const_mul (S.coeff g)
    simpa only [rotationMean,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
      mul_zero,Finset.sum_const_zero] using e
  · intro i hi
    have e := tendsto_finset_sum Finset.univ fun g _ => (hv g i hi).const_mul (S.coeff g)
    simpa only [project_apply,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
      mul_zero,Finset.sum_const_zero] using e
  · intro j hj
    simpa only [mul_zero,Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun g _ => (hc g j hj).const_mul (S.coeff g)

omit [FiniteDimensional ℂ T] [FiniteDimensional ℂ E] in
theorem aggregate_periodic {ξ : ℂ} {β : ℝ → ℂ} (m : E →ₗ[ℂ] ℂ) (u : Fin S.n → ℝ → E)
    (ht : ∀ g, Tendsto (fun t => ξ - β t - m (u g t)) atTop (𝓝 0)) :
    Tendsto (fun t => ξ - β t - m (rotationMean S.coeff u t)) atTop (𝓝 0) := by
  have e := tendsto_finset_sum Finset.univ fun g _ => (ht g).const_mul (S.coeff g)
  simpa only [rotationMean,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,S.total,one_mul,mul_zero,Finset.sum_const_zero] using e

#print axioms XuGap.NativeSchwartz.aggregate_checks
#print axioms XuGap.NativeSchwartz.aggregate_periodic
end XuGap.NativeSchwartz
