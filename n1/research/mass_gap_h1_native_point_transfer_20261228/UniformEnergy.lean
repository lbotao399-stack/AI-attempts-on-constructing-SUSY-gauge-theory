import D4Bridge.EnergySensors

/-! Outside a set of arbitrarily small measure there is a common threshold. A threshold on the whole central measure requires a null exceptional set at a fixed positive energy. -/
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
variable {W Λ : Type} [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
    (Z : ∀ t, ContinuumSector (J t) Λ (Bool × W))
    (hZ : ∀ᵐ t ∂ν, sectorConclusion (Z t))

include hZ in
theorem full_energy_union :
    ∀ᵐ t ∂ν, t ∈ ⋃ n, energySet J n := by
  filter_upwards [hZ] with t ht
  obtain ⟨n,hn⟩ := energy_grid (Z t) ht
  exact Set.mem_iUnion.mpr ⟨n,(fixed_energy_iff (Z t) ht (by positivity)).mp hn⟩

include hd hm hZ in
theorem uniform_except_small [IsFiniteMeasure ν] :
    Tendsto (fun n => ν (energySet J n)ᶜ) atTop (𝓝 0) ∧
    ∀ᵐ t ∂ν, ∀ n, t ∈ energySet J n → fixedEnergy (Z t) ((n:ℝ)+1)⁻¹ := by
  constructor
  · have ant : Antitone (fun n => (energySet J n)ᶜ) :=
      fun _ _ h => Set.compl_subset_compl.mpr (energySet_mono J h)
    have ht := tendsto_measure_iInter_atTop
      (fun n => (energySet_nullMeasurable J u hd hm n).compl) ant
      ⟨0,measure_ne_top _ _⟩
    have hz : ν (⋃ n, energySet J n)ᶜ = 0 := ae_iff.mp (full_energy_union J Z hZ)
    rw [Set.compl_iUnion] at hz
    rw [hz] at ht
    exact ht
  · filter_upwards [hZ] with t ht
    exact fun _ => (fixed_energy_iff (Z t) ht (by positivity)).mpr

include hd hZ in
theorem common_energy_iff :
    (∃ d : ℝ, 0 < d ∧ ∀ᵐ t ∂ν, fixedEnergy (Z t) d) ↔
      ∃ n : ℕ, ∀ i j, ∀ᵐ t ∂ν, ⟪u t i,(J t).HP ((n:ℝ)+1)⁻¹ (u t j)⟫_ℂ = 0 := by
  constructor
  · rintro ⟨d,hpos,h⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun i j => ?_⟩
    filter_upwards [h,hd] with t ht hu
    exact (hp_matrix_eq _ _ hu).mpr
      (lower_energy_zero (by simpa only [one_div] using hn.le) ht.2.2.2.1) i j
  · rintro ⟨n,h⟩
    refine ⟨((n:ℝ)+1)⁻¹, by positivity, ?_⟩
    filter_upwards [hd,hZ,ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with t ht hz hr
    exact (fixed_energy_iff (Z t) hz (by positivity)).mpr ((hp_matrix_eq _ _ ht).mp hr)

#print axioms XuGap.NativeSchwartz.full_energy_union
#print axioms XuGap.NativeSchwartz.uniform_except_small
#print axioms XuGap.NativeSchwartz.common_energy_iff
end XuGap.NativeSchwartz
