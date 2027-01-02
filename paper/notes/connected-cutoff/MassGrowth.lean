import MassCriterion

/-! # The comparison along a common sequence of cutoffs -/
namespace Paper.Occupied
open MeasureTheory Filter
noncomputable section
variable (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
variable (cuts : ∀ j, Lattice (n j)) (laws : ∀ j, Measure (GaugeField (n j * 2)))
variable [∀ j, IsFiniteMeasure (laws j)]
variable (hr : ∀ᶠ j in atTop, ∀ᵐ U ∂laws j, Regular (fermionLinks U))
variable (hz : ∀ᶠ j in atTop, 0 < massPartition (cuts j) (laws j) 0)
include hn hr hz

theorem mass_growth_iff :
    (∃ (m : ℕ → ℝ) (b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j in atTop,
      0 < m j ∧ m j ≤ 1 ∧ (m j)⁻¹ ≤ ((n j).val:ℝ)^b ∧
      massPartition (cuts j) (laws j) (m j) / massPartition (cuts j) (laws j) 0 ≤
        C * ((n j).val:ℝ)^d) ↔
    (∃ (b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ i ≤ 6*(n j).val^4,
      massCoeff (cuts j) (laws j) i ≤
        C * ((n j).val:ℝ)^(d+b*i) * massPartition (cuts j) (laws j) 0) := by
  constructor
  · rintro ⟨m,b,d,C,hc,hv⟩
    refine ⟨b,d,C,hc,?_⟩
    filter_upwards [hr,hz,hv] with j hj hj0 hjv
    exact mass_coeff_of_ratio (cuts j) hj hj0 hc hjv.1 hjv.2.2.1 hjv.2.2.2
  rintro ⟨b,d,C,hc,ha⟩
  refine ⟨fun j => (((n j).val:ℝ)^(b+1))⁻¹,b+1,d,2*C,by positivity,?_⟩
  filter_upwards [hr,hz,ha,hn.eventually (eventually_ge_atTop 2)] with j hj hj0 hja hjn
  obtain ⟨a,a',a''⟩ := inverse_power_mass (n j) (b+1)
  exact ⟨a,a',a'',mass_ratio_of_coeff (cuts j) hj hj0 hc hjn hja⟩

end
end Paper.Occupied
