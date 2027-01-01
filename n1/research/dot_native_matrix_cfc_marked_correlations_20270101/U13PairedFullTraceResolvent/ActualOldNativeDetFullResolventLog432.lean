import ActualOldNativeDetDerivativeAffineLog432
import ActualOldNativeDetLogShiftInfinity432
import ActualOldNativeSameWindowResolventL1432
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Exact paired whole positive-matrix resolvent representation.
Sign is flat inverse minus current inverse, yielding log det current
minus log det flat. No separate divergent integrals. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set Filter
open scoped Matrix BigOperators Topology
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetFullResolventLog432
    (A B:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hB:(B-m•(1:Matrix I I ℝ)).PosSemidef):
    (∫u in Ioi (0:ℝ),Matrix.trace ((B+u•(1:Matrix I I ℝ))⁻¹-(A+u•(1:Matrix I I ℝ))⁻¹))=
      Real.log A.det-Real.log B.det:=by
  let f:=fun u:ℝ=>Matrix.trace ((B+u•(1:Matrix I I ℝ))⁻¹-(A+u•(1:Matrix I I ℝ))⁻¹)
  let F:=fun u:ℝ=>Real.log ((B+u•(1:Matrix I I ℝ)).det)-Real.log ((A+u•(1:Matrix I I ℝ)).det)
  have hi:IntegrableOn f (Ioi 0):=by
    simp only [f,Matrix.trace]
    exact integrable_finset_sum _ fun i _=>actualOldNativeSameWindowResolventDiffL1432 B A m hm hB hA i i
  have hDeriv(u:ℝ)(hu:0≤u):HasDerivAt F (f u) u:=by
    have hdet (C:Matrix I I ℝ)(hC:(C-m•(1:Matrix I I ℝ)).PosSemidef):
        (C+u•(1:Matrix I I ℝ)).det≠0:=isUnit_iff_ne_zero.mp
          ((Matrix.isUnit_iff_isUnit_det _).mp (actualOldNativePositiveFloorPosDef432 _ (m+u)
            (by linarith) (actualOldNativeShiftedFloor432 C m u hC)).isUnit)
    have hB':=actualOldNativeDetDerivativeAffineLog432 B (1:Matrix I I ℝ) u (hdet B hB)
    have hA':=actualOldNativeDetDerivativeAffineLog432 A (1:Matrix I I ℝ) u (hdet A hA)
    have h:=hB'.sub hA'
    change HasDerivAt F (((B+u•(1:Matrix I I ℝ))⁻¹*1).trace-
      ((A+u•(1:Matrix I I ℝ))⁻¹*1).trace) u at h
    rw [Matrix.mul_one,Matrix.mul_one,←Matrix.trace_sub] at h
    exact h
  have hFin(v:ℝ)(hv:0≤v):(∫u in (0:ℝ)..v,f u)=F v-F 0:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      apply hDeriv
      rw [uIcc_of_le hv] at hu
      exact hu.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hA' := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hB' : Tendsto (fun v:ℝ=>F v-F 0) atTop (𝓝 (-F 0)):=by
    simpa using (actualOldNativeDetLogShiftInfinity432 B A).sub_const (F 0)
  have hC:=hB'.congr' (eventually_ge_atTop (0:ℝ) |>.mono fun v hv=>(hFin v hv).symm)
  simpa [F,f] using tendsto_nhds_unique hA' hC
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetFullResolventLog432
