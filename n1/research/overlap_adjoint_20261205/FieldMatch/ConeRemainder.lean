import ConeTaylor

/-! # The sole spatial trace passes through an integrable fifth remainder -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric

variable {F : ℕ → ℝ → ℂ} {x s : ℝ} {q : ℂ}

theorem cone_kernel_bound (F : ℕ → ℝ → ℂ) (h : 0 ≤ x) (hs : x < s) :
    ‖cone_kernel F x s‖ ≤ ‖cone_kernel F 0 s‖ := by
  simp only [cone_kernel,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _) _ 4
  rw [abs_of_neg (sub_neg.mpr hs), abs_of_neg (sub_neg.mpr (h.trans_lt hs))]
  linarith

theorem cone_kernel_limit (p : ContinuousOn (F 5) (Ioc 0 1))
    (w : Integrable (cone_kernel F 0) cone_interval) :
    Tendsto (fun x => ∫ s in x..1, cone_kernel F x s) (𝓝[>] (0:ℝ))
      (𝓝 (∫ s in (0:ℝ)..1, cone_kernel F 0 s)) := by
  let A := fun x : ℝ => (Ioc x 1).indicator (cone_kernel F x)
  have a : Tendsto (fun x => ∫ s, A x s ∂cone_interval) (𝓝[>] (0:ℝ))
      (𝓝 (∫ s, cone_kernel F 0 s ∂cone_interval)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖cone_kernel F 0 s‖) _ _ w.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have c : Continuous (fun x => cone_kernel F x s) := by
        unfold cone_kernel
        fun_prop
      refine (c.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs.1] with x hx
      exact (indicator_of_mem (show s ∈ Ioc x 1 from ⟨hx.2,hs.2⟩) _).symm
    · exact Eventually.of_forall fun x => by
        have c : ContinuousOn (cone_kernel F x) (Ioc 0 1) := by
          unfold cone_kernel
          fun_prop
        exact (c.aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      filter_upwards with s
      by_cases hs : s ∈ Ioc x 1
      · rw [show A x s = _ from indicator_of_mem hs (cone_kernel F x)]
        exact cone_kernel_bound F hx.le hs.1
      simp only [A,indicator_of_not_mem hs,norm_zero,norm_nonneg]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine a.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
  have sub : Ioc x 1 ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_left hx.1.le
  unfold A cone_interval
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr sub,intervalIntegral.integral_of_le hx.2]

theorem cone_taylor_trace (p : ∀ i : ℕ, i ≤ 5 → ContinuousOn (F i) (Ioc 0 1))
    (d : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i : ℕ, i < 5 → HasDerivAt (F i) (F (i+1) s) s)
    (w : Integrable (cone_kernel F 0) cone_interval)
    (e : Tendsto (F 0) (𝓝[>] (0:ℝ)) (𝓝 q)) :
    q = cone_taylor F 0 1 - ∫ t in (0:ℝ)..1, cone_kernel F 0 t := by
  have c : Continuous (fun x => cone_taylor F x 1) := by
    unfold cone_taylor
    fun_prop
  have k : Tendsto (fun x => cone_taylor F x 1) (𝓝[>] (0:ℝ)) (𝓝 (cone_taylor F 0 1)) :=
    c.continuousAt.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique e
  refine (k.sub (cone_kernel_limit (p 5 le_rfl) w)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
  exact (cone_taylor_integral p d x hx).symm.trans (cone_taylor_diagonal F x)

#print axioms XuGap.EnergyUnits.cone_kernel_bound
#print axioms XuGap.EnergyUnits.cone_kernel_limit
#print axioms XuGap.EnergyUnits.cone_taylor_trace

end EnergyUnits
end XuGap
