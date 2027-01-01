import ChargeLimit.DiskJetStep

/-! Identify the analytic quadratic term by the punctured real secant, including vanishing first variation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.DiskJet

variable {f : ℂ → ℂ} {L r M a b : ℝ} {z : ℂ}

def Second (f : ℂ → ℂ) (q : ℂ) :=
  Tendsto (fun t : ℝ => f t / (t:ℂ)^2) (𝓝[≠] 0) (𝓝 q)

variable {q : ℂ}

lemma Region.axis (h : Region f L r M) :
    Tendsto (fun t : ℝ => f t) (𝓝[≠] 0) (𝓝 (f 0)) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  exact h.center.1.continuousAt.tendsto.comp ht

theorem match_terms (h : Region f L r M) (h0 : f 0 = 0) (hc : Second f q) :
    step f 0 = 0 ∧ step (step f) 0 = q := by
  have hh : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  unfold Second at hc
  have h1 : step f 0 = 0 := by
    have he := hh.mul hc
    rw [zero_mul] at he
    refine tendsto_nhds_unique h.slope.axis (he.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from ht)
    rw [step,dslope_of_ne _ hn,slope_def_field,h0,sub_zero,sub_zero]
    field_simp
  refine ⟨h1,tendsto_nhds_unique h.slope.slope.axis (hc.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from ht)
  rw [step,dslope_of_ne _ hn,slope_def_field,h1,sub_zero,sub_zero,
    step,dslope_of_ne _ hn,slope_def_field,h0,sub_zero,sub_zero,div_div,sq]

end ChargeLimit.DiskJet
