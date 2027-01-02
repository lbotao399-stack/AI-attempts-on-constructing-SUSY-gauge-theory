import TargetThinNull.Side

/-! A tolerance can be fixed before choosing either index or a new coefficient vector. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
theorem moving {ι A B : Type*} [MetricSpace A] [MetricSpace B]
    {l : Filter ι} {R : ι → A} {y : A} {b : B}
    {f : A × B → ℝ} (hc : ContinuousAt f (y,b))
    (t : Tendsto R l (𝓝 y))
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in l, ∃ b' : B,
      dist b' b ≤ ε ∧ f (R i,b') ≤ ε) : f (y,b) ≤ 0 := by
  by_contra! hf
  obtain ⟨δ,hδ,e⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hf)
  obtain ⟨i,⟨b',hb',hfb⟩,hi⟩ :=
    ((h (min δ (f (y,b)) / 2) (half_pos (lt_min hδ hf))).and_eventually
      (Metric.tendsto_nhds.mp t δ hδ)).exists
  have hd : dist (R i,b') (y,b) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hi (hb'.trans_lt ((half_lt_self (lt_min hδ hf)).trans_le (min_le_left ..)))
  have eu := e hd
  rw [Real.dist_eq,abs_lt] at eu
  linarith [eu.1,min_le_right δ (f (y,b))]

end
end TargetThinNull

#print axioms TargetThinNull.moving
