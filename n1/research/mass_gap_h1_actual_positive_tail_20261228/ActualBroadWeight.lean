import XuGap.ShellDerivative
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace XuGap
def actualBroadWeight (h : Momentum → ℝ) (n : ℕ) (x : Momentum) : ℝ :=
  (1+(n:ℝ))*h ((1+(n:ℝ))⁻¹ • x)

theorem actualBroadWeight_integrable (h : Momentum → ℝ) (hi : Integrable h) (n : ℕ) :
    Integrable (actualBroadWeight h n) :=
  (hi.comp_smul (inv_ne_zero (by positivity))).const_mul _

theorem actualBroadWeight_dominates (h : Momentum → ℝ) (hp : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (_hi : Integrable h) (h0 : 0 < h 0)
    (g : 𝓢(Momentum,ℂ)) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, (∫ x, max 0 (‖inverseKernel g x‖-actualBroadWeight h n x)) ≤ ε := by
  let k (n : ℕ) (x : Momentum) := max 0 (‖inverseKernel g x‖-actualBroadWeight h n x)
  have ht : Tendsto (fun n => ∫ x,k n x) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ:=volume)
      (F:=k) (f:=fun _ => (0:ℝ)) (fun x => ‖inverseKernel g x‖)
      (fun n => by
        dsimp [k,actualBroadWeight]
        exact (continuous_const.max ((inverseKernel g).continuous.norm.sub
          (continuous_const.mul (hc.comp (continuous_const.smul continuous_id))))).aestronglyMeasurable)
      (inverseKernel g).integrable.norm
      (fun n => Eventually.of_forall fun x => by
        have hh : 0 ≤ actualBroadWeight h n x := mul_nonneg (by positivity) (hp _)
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le (norm_nonneg _) (sub_le_self _ hh))
      (Eventually.of_forall fun x => by
        have hbase : Tendsto (fun n : ℕ => (1+(n:ℝ))⁻¹ • x) atTop (𝓝 0) := by
          simpa [one_div,add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat.smul_const x
        have hv := hc.continuousAt.tendsto.comp hbase
        have hlow : ∀ᶠ n : ℕ in atTop, h 0/2 < h ((1+(n:ℝ))⁻¹ • x) :=
          hv.eventually (lt_mem_nhds (show h 0/2 < h 0 by linarith))
        have hlarge : ∀ᶠ n : ℕ in atTop, ‖inverseKernel g x‖/(h 0/2) ≤ (n:ℝ) :=
          tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlow,hlarge] with n hlow hlarge
        change (0:ℝ) = max 0 (‖inverseKernel g x‖-(1+(n:ℝ))*h ((1+(n:ℝ))⁻¹ • x))
        have hh := (div_le_iff₀ (by positivity : 0 < h 0/2)).mp hlarge
        have hh' := mul_le_mul_of_nonneg_left hlow.le (show 0 ≤ 1+(n:ℝ) by positivity)
        have hn : 0 ≤ (n:ℝ) := by positivity
        exact (max_eq_left (by nlinarith)).symm)
    simpa using H
  exact (ht.eventually (gt_mem_nhds he)).exists.imp fun _ hn => hn.le

#print axioms XuGap.actualBroadWeight_integrable
#print axioms XuGap.actualBroadWeight_dominates
end XuGap
