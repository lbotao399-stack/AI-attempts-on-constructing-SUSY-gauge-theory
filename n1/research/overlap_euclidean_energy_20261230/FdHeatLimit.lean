import FdHeatClaim
import ChVHeat
import GoT.Proof.CalculusLaws

/-!
# Strong convergence of the positive semigroup at its boundary
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

open GoT.CalculusLaws

theorem boundary (B : T.U.BorelCalculus) (v : T.H) :
    Tendsto (fun t : ℝ => B.read (heat t) v) (𝓝[>] 0) (𝓝 v) := by
  let f (t : ℝ) (p : E4) := heat t p + (-1 : ℂ) * 1
  letI := B.finite v
  have b (t : ℝ) (h : 0 < t) : BddSymbol (f t) :=
    add_bdd (heat_bdd h.le) (mul_bdd (const_bdd _) (const_bdd _))
  have j : Tendsto (fun t => ∫ p, ‖f t p‖ ^ 2 ∂B.μ v) (𝓝[>] 0) (𝓝 0) := by
    have r := tendsto_integral_filter_of_dominated_convergence
      (μ := B.μ v) (l := 𝓝[>] (0 : ℝ)) (F := fun t p => ‖f t p‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ => (4 : ℝ))
    simp only [integral_zero] at r
    apply r
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact ((b t h).1.norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t h
      refine .of_forall fun p => ?_
      have d : ‖f t p‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        simp only [neg_mul,one_mul,norm_neg,norm_one]
        linarith [heat_le (le_of_lt h) p]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (f t p)]
    · exact integrable_const _
    · refine .of_forall fun p => ?_
      have c : Continuous (fun t : ℝ => ‖f t p‖ ^ 2) := by unfold f heat;fun_prop
      simpa [f,heat] using (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have k := j.sqrt
  rw [Real.sqrt_zero] at k
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  rw [← B.square _ (b t h),Real.sqrt_sq (norm_nonneg _)]
  unfold f
  rw [B.add _ _ (heat_bdd (le_of_lt h)) (mul_bdd (const_bdd _) (const_bdd _)),
    B.smul _ _ (const_bdd 1),B.one,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,neg_one_smul,sub_eq_add_neg]

#print axioms FieldReconstruction.boundary
end FieldReconstruction
