import ChargeLimit.ContactDensity

/-! On the closed regular set the Pfaffian is continuous. The zero
weight masks the entire complement, also at collar boundaries. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Complex Filter MeasureTheory
open scoped Topology

variable {c : SU2 → ℝ}

theorem density_continuous (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Continuous (density (N:=N) β c) := by
  let D := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  let Z := {U : GaugeField (N*2) | wilsonWeight β c U = 0}
  have hd : IsClosed D := regular_closed.preimage links_continuous
  have hw : Continuous (wilsonWeight (N:=N*2) β c) := (wilsonFamily N β hc).continuous
  have hz : IsClosed Z := isClosed_eq hw continuous_const
  have he : D ∪ Z = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro U
    by_cases h : wilsonWeight β c U = 0
    · exact Or.inr h
    exact Or.inl ((wilsonFamily N β hc).regular U h)
  have fr : ContinuousOn (density β c) D :=
    hw.continuousOn.mul (Complex.continuous_re.comp_continuousOn
      ((integral_continuous (opposite N) 0 0).comp links_continuous.continuousOn
        fun _ h => h))
  have fz : ContinuousOn (density β c) Z := by
    refine (continuousOn_const (c:=(0:ℝ))).congr ?_
    intro U h
    change wilsonWeight β c U = 0 at h
    simp [density,h]
  rw [← continuousOn_univ,← he]
  exact fr.union_of_isClosed fz hd hz

theorem weighted_positive (β : ℝ) (hc : IsCutoff c)
    {F : GaugeField (N*2) → ℝ} (hf : Continuous F)
    (hn : ∀ U, 0 ≤ F U) (hh : ∀ S ∈ 𝓝 (trivialField (N*2)), ∃ U ∈ S, 0 < F U) :
    0 < ∫ U, F U * density β c U ∂gaugeMeasure (N*2) := by
  have hd := density_continuous N β hc
  have h := hf.mul hd
  have hg := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ:=gaugeMeasure (N*2))
  rw [integral_pos_iff_support_of_nonneg
    (fun U => mul_nonneg (hn U) (density_nonneg hc U)) hg]
  obtain ⟨U,hU,hFU⟩ := hh _ (hd.continuousAt.eventually
    (lt_mem_nhds (density_free N β hc)))
  have hp : 0 < F U * density β c U := mul_pos hFU hU
  refine Measure.measure_pos_of_mem_nhds (x:=U) _ ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with V hV
  exact ne_of_gt hV

end ChargeLimit.Contact
