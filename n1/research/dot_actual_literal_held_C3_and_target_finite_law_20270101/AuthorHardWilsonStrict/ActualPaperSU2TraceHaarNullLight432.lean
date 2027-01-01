import ActualPaperSU2CayleyTraceLight432
import ActualOldCayleyTraceRootCount432
import ActualOldMeasureUniformFiniteOverlap432
namespace Paper
open YM Matrix MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- The trace level with nonzero trace is Haar null in the actual native SU2.
    No sphere parametrization or absolute continuity assumption is used. -/
theorem actualPaperSU2TraceHaarNull432 (τ:ℝ) (hτ:τ≠0):
    YM.CF.SU.group.probHaar {u:YM.CF.SU.E | (YM.CF.SU.fund u).trace.re=τ}=0 :=by
  classical
  let S:Set YM.CF.SU.E:={u|(YM.CF.SU.fund u).trace.re=τ}
  have hs : MeasurableSet S := (isClosed_eq
    (Complex.continuous_re.comp (Continuous.matrix_trace YM.CF.SU.fund_cont)) continuous_const).measurableSet
  let A(n:ℕ)(i:Fin n):Set YM.CF.SU.E:=
    (fun u=>actualPaperCayleyGroup432 i.val * u) ⁻¹' S
  apply ActualOldMeasureUniformFiniteOverlap.vanish YM.CF.SU.group.probHaar 2 S A
  · intro n i; exact hs.preimage (measurable_const_mul _)
  · intro n i; exact measure_preimage_mul _ _ _
  · intro n u
    let a:=(YM.CF.SU.fund u 0 0).re
    let b:=(YM.CF.SU.fund u 0 0).im
    have hcount:=ActualOldCayleyTraceRootCount.count a b τ hτ n
    have hsub : Finset.univ.filter (fun i:Fin n=>u∈ A n i) ⊆
      Finset.univ.filter (fun i:Fin n=>(-2*a-τ)*(i.val:ℝ)^2-4*b*(i.val:ℝ)+(2*a-τ)=0):=by
        intro i hi
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, actualPaperCayleyTrace432 i.val τ u (Finset.mem_filter.mp hi).2⟩
    have hc: (Finset.univ.filter (fun i:Fin n=>u∈ A n i)).card≤2 :=
      (Finset.card_le_card hsub).trans hcount
    simp only [Set.indicator_apply,Pi.one_apply,Finset.sum_ite,Finset.sum_const_zero,
      add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
end
end Paper
#print axioms Paper.actualPaperSU2TraceHaarNull432
