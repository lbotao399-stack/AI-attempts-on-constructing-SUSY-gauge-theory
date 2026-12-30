import ToVPInput

/-! Positive profiles act as a contractive averaging operation and
recover continuous values on their compact support set. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace OSInsertion
variable {X : Type} [MeasureSpace X] [MetricSpace X] [OpensMeasurableSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)] {C : Set X} {f : X → ℂ} {p : X → ℝ}

theorem integrable_avg (k : IsCompact C) (b : Bump C p) (a : ContinuousOn f C) :
    Integrable (fun y => p y • f y) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := C) ?_).mp
    ((b.cont.continuousOn.smul a).integrableOn_compact k)
  intro y hy
  apply b.supp
  exact fun h => hy (by simp only [h,zero_smul])

theorem size_avg (k : IsCompact C) (b : Bump C p) (a : ContinuousOn f C)
    {M : ℝ} (h : ∀ y, p y ≠ 0 → ‖f y‖ ≤ M) : ‖average p f‖ ≤ M := by
  have i : Integrable p := (integrableOn_iff_integrable_of_support_subset b.supp).mp
    (b.cont.continuousOn.integrableOn_compact k)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (integrable_avg k b a).norm (i.mul_const M) ?_).trans_eq ?_)
  · intro y
    simp only [norm_smul,Real.norm_of_nonneg (b.pos y)]
    by_cases e : p y = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (h y e) (b.pos y)
  rw [integral_mul_const,b.unit,one_mul]

theorem limit_avg {ι : Type} [Preorder ι] {r : ι → X → ℝ} {x : X}
    (k : IsCompact C) (h : Localized C x r) (a : ContinuousOn f C) :
    Tendsto (fun i => average (r i) f) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,d,l⟩ := Metric.continuousWithinAt_iff.mp (a x h.at_point) (ε/2) (half_pos e)
  filter_upwards [h.shrink δ d] with i hi
  have b := h.bump i
  have eq : average (r i) f - f x = average (r i) (fun y => f y - f x) := by
    unfold average
    simp only [smul_sub,integral_sub (integrable_avg k b a)
      (integrable_avg k b (continuousOn_const (c := f x))),integral_smul_const,b.unit,one_smul]
  rw [dist_eq_norm,eq]
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply size_avg k b (a.sub continuousOn_const)
  intro y hy
  exact (dist_eq_norm _ _).symm.le.trans (l (b.supp hy) (hi y hy)).le

#print axioms OSInsertion.integrable_avg
#print axioms OSInsertion.size_avg
#print axioms OSInsertion.limit_avg
end OSInsertion
