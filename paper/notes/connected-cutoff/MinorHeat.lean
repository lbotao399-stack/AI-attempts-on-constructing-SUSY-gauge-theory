import MinorGrowth
import MarkedLimit

/-! # Truncating the trace for physical marked correlations

The same finite law, including the retained local factor, enters both
partition functions. The hypothesis involves only vacuum quantities
and the bare parameters. There is no per-insertion growth hypothesis. -/
namespace Paper.Occupied
open MeasureTheory Filter ConnectedCutoff Reflection
open scoped Topology
noncomputable section

theorem mass_heat_limit {k : ℕ}
    (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (cut : ∀ j, Lattice (n j)) (μ : ∀ j, Measure (GaugeField (n j * 2)))
    [∀ j, IsFiniteMeasure (μ j)] (m : ℕ → ℝ)
    (x : ∀ j, Fin k → Lattice (n j)) (l : Fin k → Field) (Z : ℕ → Matrix Field Field ℂ)
    {b c d : ℕ} {A C : ℝ} (ha : 0 ≤ A)
    (h : ∀ᶠ j in atTop, ∀ᵐ U ∂μ j, Regular (fermionLinks U))
    (h0 : ∀ᶠ j in atTop, 0 < massPartition (cut j) (μ j) 0)
    (hm : ∀ᶠ j in atTop, 0 < m j ∧ m j ≤ 1 ∧ (m j)⁻¹ ≤ ((n j).val:ℝ)^b)
    (hz : ∀ᶠ j in atTop, ∀ i, (∑ a, ‖Z j (l i) a‖) ≤ A * ((n j).val:ℝ)^c)
    (hv : ∀ᶠ j in atTop, massPartition (cut j) (μ j) (m j) /
      massPartition (cut j) (μ j) 0 ≤ C * ((n j).val:ℝ)^d) :
    let V := fun j (U : GaugeField (n j * 2)) => ‖gluinoIntegral (cut j) (fermionLinks U) 0 0‖
    let F := fun j (U : GaugeField (n j * 2)) =>
      amplitude (cut j) (fermionLinks U) (column (x j) l (Z j) U)
    Tendsto (fun j =>
      (∫ U, (allOrdersRatio (cut j) U : ℂ) * F j U ∂μ j) /
        ((∫ U, allOrdersRatio (cut j) U * V j U ∂μ j : ℝ) : ℂ) -
      (∫ U, F j U ∂μ j) / ((∫ U, V j U ∂μ j : ℝ) : ℂ)) atTop (𝓝 0) := by
  intro V F
  refine marked_limit n hn cut μ V F h ?_ ((b+c)*k+d) ((12*A)^k*C) ?_
  · filter_upwards [h,h0] with j hj hj0
    exact ⟨ae_of_all _ fun U => norm_nonneg _,hj0,
      amplitude_integrable _ hj (column_tame (x j) l (Z j)),(gluino_mass_integrable _ hj 0).norm⟩
  filter_upwards [h,h0,hm,hz,hv] with j hj hj0 hmass hrow hratio
  exact mass_moment_power (cut j) hj hj0 hmass.1 hmass.2.1 (x j) l (Z j) ha
    hmass.2.2 hrow hratio

end
end Paper.Occupied
