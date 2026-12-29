import D4Bridge.MeasuredMass

/-! The integral always tends to zero under pointwise gaps and finite central measure. It vanishes at a finite index exactly when one positive threshold works almost everywhere. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Ξ → JointSpectrum H) (u : Ξ → ℕ → H) (hd : ∀ᵐ t ∂ν, DenseRange (u t))
    (hm : ∀ n i j : ℕ, Measurable fun t =>
      ⟪u t i,(J t).HP ((n:ℝ)+1)⁻¹ (u t j)⟫_ℂ)

def measuredEnergy (ν : Measure Ξ) (n : ℕ) : ℝ≥0∞ := ∫⁻ t, probeMass J u n t ∂ν

include hd hm in
theorem measured_energy_zero (n : ℕ) :
    measuredEnergy J u ν n = 0 ↔ ∀ᵐ t ∂ν, (J t).HP ((n:ℝ)+1)⁻¹ = 0 := by
  unfold measuredEnergy
  rw [lintegral_eq_zero_iff (probeMass_measurable J u hm n)]
  constructor
  · intro h
    filter_upwards [hd,h] with t ht he
    exact (hp_matrix_eq _ _ ht).mp ((probeMass_zero _ _ _ _).mp he)
  · intro h
    filter_upwards [hd,h] with t ht he
    exact (probeMass_zero _ _ _ _).mpr ((hp_matrix_eq _ _ ht).mpr he)

theorem measured_energy_le (n : ℕ) :
    measuredEnergy J u ν n ≤ ν (energySet J n)ᶜ := by
  refine le_trans (lintegral_mono ?_) (lintegral_indicator_one_le _)
  intro t
  by_cases h : t ∈ (energySet J n)ᶜ
  · rw [Set.indicator_of_mem h]
    exact probeMass_le _ _ _ _
  · rw [Set.indicator_of_not_mem h]
    have hz : (J t).HP ((n:ℝ)+1)⁻¹ = 0 := not_not.mp h
    exact ((probeMass_zero J u n t).mpr (by simp [hz])).le

variable {W Λ : Type} [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
    (Z : ∀ t, ContinuumSector (J t) Λ (Bool × W))
    (hZ : ∀ᵐ t ∂ν, sectorConclusion (Z t))

include hd hm hZ in
theorem measured_energy_limit [IsFiniteMeasure ν] :
    Tendsto (measuredEnergy J u ν) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (uniform_except_small J u hd hm Z hZ).1 (fun _ => zero_le _) (measured_energy_le J u)

include hd hm hZ in
theorem measured_energy_iff :
    (∃ d : ℝ, 0 < d ∧ ∀ᵐ t ∂ν, fixedEnergy (Z t) d) ↔
      ∃ n, measuredEnergy J u ν n = 0 := by
  rw [common_energy_iff J u hd Z hZ]
  apply exists_congr
  intro n
  rw [measured_energy_zero J u hd hm n]
  constructor
  · intro h
    filter_upwards [hd,ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with t ht he
    exact (hp_matrix_eq _ _ ht).mp he
  · intro h i j
    filter_upwards [hd,h] with t ht he
    exact (hp_matrix_eq _ _ ht).mpr he i j

#print axioms XuGap.NativeSchwartz.measuredEnergy
#print axioms XuGap.NativeSchwartz.measured_energy_zero
#print axioms XuGap.NativeSchwartz.measured_energy_le
#print axioms XuGap.NativeSchwartz.measured_energy_limit
#print axioms XuGap.NativeSchwartz.measured_energy_iff
end XuGap.NativeSchwartz
