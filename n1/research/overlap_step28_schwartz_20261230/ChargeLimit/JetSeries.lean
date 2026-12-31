import ChargeLimit.JetTaylor

/-! The real Taylor estimate gives a convergent formal
multilinear series on an explicit metric ball. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff NNReal ENNReal
namespace ChargeLimit.Heat.Jets
variable {f : ℝ → ℝ} {x h A M : ℝ} {n k : ℕ}

lemma taylor_limit (hf : ContDiff ℝ ∞ f) (hb : Bound f A M)
    (ha : 0 < A) (hh : |h| < A⁻¹) (x : ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1), series f x k (fun _ => h))
      atTop (𝓝 (f (x+h))) := by
  have hu : A*|h| < 1 := by
    simpa only [mul_inv_cancel₀ ha.ne'] using mul_lt_mul_of_pos_left hh ha
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg ha.le (abs_nonneg _)) hu).comp (tendsto_add_atTop_nat 1)).const_mul M
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_sub_rev]
  exact remainder hf hb n x h

lemma series_radius (hb : Bound f A M) (ha : 0 < A) (x : ℝ) :
    (ENNReal.ofNNReal ⟨A⁻¹,by positivity⟩) ≤ (series f x).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ M
  intro n
  rw [series,FormalMultilinearSeries.ofScalars_norm,norm_div,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  change _ * (A⁻¹)^n ≤ M
  refine (mul_le_mul_of_nonneg_right (hb n x) (by positivity : 0 ≤ (A⁻¹)^n)).trans ?_
  rw [mul_assoc,← mul_pow,mul_inv_cancel₀ ha.ne',one_pow,mul_one]

theorem expansion (hf : ContDiff ℝ ∞ f) (hb : Bound f A M) (ha : 0 < A) (x : ℝ) :
    HasFPowerSeriesOnBall f (series f x) x (ENNReal.ofNNReal ⟨A⁻¹,by positivity⟩) := by
  have hu := series_radius hb ha x
  have hh : 0 < (ENNReal.ofNNReal ⟨A⁻¹,by positivity⟩) :=
    ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (inv_pos.mpr ha))
  refine ⟨hu,hh,?_⟩
  intro h hmem
  have hs := ((series f x).hasFPowerSeriesOnBall (hh.trans_le hu)).hasSum
    (y := h) (Metric.eball_subset_eball hu hmem)
  rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hmem
  have he := tendsto_nhds_unique (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (taylor_limit hf hb ha hmem x)
  rw [← he]
  exact hs

theorem real_analytic (hf : ContDiff ℝ ∞ f) (hb : Bound f A M) (ha : 0 < A) (x : ℝ) :
    AnalyticAt ℝ f x := ⟨_,_,expansion hf hb ha x⟩

end ChargeLimit.Heat.Jets
