import PartitionBound

/-!
# A finite family attaining the density norm for a simple function

This uses the fibers of the simple representative. A zero fiber
of infinite reference mass is allowed.
-/
noncomputable section
open MeasureTheory Set Finset
namespace E07.Review

variable {W V : Type*} [MeasurableSpace W] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {μ : Measure W}

theorem simple_partition (g : Lp.simpleFunc V 1 μ) :
    ∃ (a : Finset V) (S : V → Set W), (∀ i ∈ a, MeasurableSet (S i)) ∧
      (a : Set V).Pairwise (Function.onFun Disjoint S) ∧
      ‖(g : Lp V 1 μ)‖ = ∑ i ∈ a, ‖densityMeasure (g : Lp V 1 μ) (S i)‖ := by
  let f := Lp.simpleFunc.toSimpleFunc g
  let a := f.range
  let S (i : V) := (⇑f) ⁻¹' {i}
  let F := (g : Lp V 1 μ)
  have hf : ⇑f =ᵐ[μ] ⇑F := Lp.simpleFunc.toSimpleFunc_eq_toFun g
  have h (i) (_ : i ∈ a) : MeasurableSet (S i) := f.measurableSet_fiber i
  have d : (a : Set V).Pairwise (Function.onFun Disjoint S) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun w hwi hwj =>
      hij ((show f w = i from hwi).symm.trans hwj)
  have e : (⋃ i ∈ a, S i) = Set.univ := by
    ext w
    simp only [mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨f w,SimpleFunc.mem_range.mpr ⟨w,rfl⟩,rfl⟩
  refine ⟨a,S,h,d,?_⟩
  rw [L1.norm_eq_integral_norm, ← setIntegral_univ, ← e,
    integral_finset_biUnion a h d (fun _ _ => (L1.integrable_coeFn F).norm.integrableOn)]
  refine sum_congr rfl fun i hi => ?_
  have hc : (fun w => F w) =ᵐ[μ.restrict (S i)] fun _ => i := by
    filter_upwards [ae_restrict_of_ae hf, ae_restrict_mem (μ := μ) (h i hi)] with w hw hw'
    exact hw.symm.trans hw'
  rw [densityMeasure_apply F (h i hi),integral_congr_ae hc,integral_congr_ae (show (fun w => ‖F w‖) =ᵐ[μ.restrict (S i)] fun _ => ‖i‖ from
       hc.mono (fun w hw => congrArg norm hw)),
     setIntegral_const,setIntegral_const,norm_smul,Real.norm_of_nonneg measureReal_nonneg,
     smul_eq_mul]

#print axioms E07.Review.simple_partition
end E07.Review
