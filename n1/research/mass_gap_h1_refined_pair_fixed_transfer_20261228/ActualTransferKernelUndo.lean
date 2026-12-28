import XuGap.ShortTime
import XuGap.TimeShell
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap
namespace XuGap
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
 (T:ℝ→F→L[ℂ] F) (hc:Continuous T) (hadd:∀ t s,T (t+s)=T t*T s)
 (hcon:∀ t,‖T t‖≤1) (g:TimeTest)
omit [CompleteSpace F] in
include hc hcon in
theorem actualTransferKernel_integrable (B:F):
    Integrable (fun s:ℝ=>g s • T s B):=by
  refine (g.integrable.norm.mul_const ‖B‖).mono' ?_ ?_
  · exact (g.continuous.smul (hc.clm_apply continuous_const)).aestronglyMeasurable
  · filter_upwards with s
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (((T s).le_opNorm B).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hcon s))) (norm_nonneg _)
include hc hcon hadd in
theorem actualTransferKernel_shift (B:F)
    (hB:B=∫ s:ℝ,g s • T s B) (t:ℝ):
    T t B=∫ s:ℝ,g (s-t) • T s B:=by
  calc
    _ = T t (∫ s:ℝ,g s • T s B):=congrArg (T t) hB
    _ = ∫ s:ℝ,T t (g s • T s B):=
      ((T t).integral_comp_comm (actualTransferKernel_integrable T hc hcon g B)).symm
    _ = ∫ s:ℝ,g s • T (s+t) B:=by
      apply integral_congr_ae
      filter_upwards with s
      rw [map_smul,add_comm s t,hadd,ContinuousLinearMap.mul_apply]
    _ = _ :=by
      rw [←integral_add_right_eq_self (fun s:ℝ=>g (s-t) • T s B) t]
      simp
include hc hcon hadd in
theorem actualTransferKernel_distance (B:F)
    (hB:B=∫ s:ℝ,g s • T s B) (t:ℝ):
    ‖B-T t B‖≤(∫ s:ℝ,‖g s-g (s-t)‖)*‖B‖:=by
  have hgi:Integrable (fun s:ℝ=>g (s-t)):=g.integrable.comp_sub_right t
  have hi:Integrable (fun s:ℝ=>g (s-t) • T s B):=by
    refine (hgi.norm.mul_const ‖B‖).mono' ?_ ?_
    · exact ((g.continuous.comp (continuous_id.sub continuous_const)).smul
        (hc.clm_apply continuous_const)).aestronglyMeasurable
    · filter_upwards with s
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (((T s).le_opNorm B).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hcon s))) (norm_nonneg _)
  have heq:B-T t B=∫ s:ℝ,(g s-g (s-t)) • T s B:=by
    rw [actualTransferKernel_shift T hc hadd hcon g B hB t]
    calc
      _ = (∫ s:ℝ,g s • T s B) - ∫ s:ℝ,g (s-t) • T s B:=congrArg (fun z:F=>z-∫ s:ℝ,g (s-t) • T s B) hB
      _ = _ :=by
        simp_rw [sub_smul]
        rw [integral_sub (actualTransferKernel_integrable T hc hcon g B) hi]
  rw [heq,←integral_mul_const]
  refine norm_integral_le_of_norm_le ((g.integrable.sub hgi).norm.mul_const _) ?_
  filter_upwards with s
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (((T s).le_opNorm B).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hcon s))) (norm_nonneg _)

include hc hadd hcon in
theorem actualTransferKernel_remove (B:F)
    (hB:B=∫ s:ℝ,g s • T s B) (f:ContDiffBump (0:ℝ))
    (hf:∀ t:ℝ,‖t‖≤f.rOut→(∫ s:ℝ,‖g s-g (s-t)‖)≤1/2):
    ‖B‖≤2*‖timeAverage f T B‖:=by
  apply timeAverage_removal f hc B
  intro t ht
  exact (actualTransferKernel_distance T hc hadd hcon g B hB t).trans (by
    have :=mul_le_mul_of_nonneg_right (hf t ht) (norm_nonneg B)
    linarith)

#print axioms XuGap.actualTransferKernel_integrable
#print axioms XuGap.actualTransferKernel_shift
#print axioms XuGap.actualTransferKernel_distance
#print axioms XuGap.actualTransferKernel_remove
end XuGap
