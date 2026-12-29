import D4Bridge.DiagonalMass
import D4Bridge.UniformEnergy

/-! Use only the measured probability difference for each probe. The a.e. equivalence for all grid energies uses a single exceptional set. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Ξ → JointSpectrum H) (u : Ξ → ℕ → H) (hd : ∀ᵐ t ∂ν, DenseRange (u t))
    (hc : ∀ n i : ℕ, Measurable fun t =>
      ‖(J t).cut ((n:ℝ)+1)⁻¹ (u t i)‖ ^ 2 - ‖(J t).cut 0 (u t i)‖ ^ 2)
variable {W Λ : Type} [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
    (Z : ∀ t, ContinuumSector (J t) Λ (Bool × W))
    (hZ : ∀ᵐ t ∂ν, sectorConclusion (Z t))

include hd hZ in
theorem diagonal_detect :
    ∀ᵐ t ∂ν, ∀ n : ℕ, (diagonalCost J u n t = 0 ↔
      fixedEnergy (Z t) ((n:ℝ)+1)⁻¹) ∧ (diagonalCost J u n t = 0 ↔ t ∈ energySet J n) := by
  filter_upwards [hd,hZ] with t ht hz
  intro n
  have e : 0 < ((n:ℝ)+1)⁻¹ := by positivity
  have h := (diagonal_zero J u n t).trans (fixed_by_counts (Z t) hz e (u t) ht).symm
  exact ⟨h,h.trans (fixed_energy_iff (Z t) hz e)⟩

include hd hc hZ in
theorem diagonal_limit [IsFiniteMeasure ν] :
    Tendsto (fun n => ν (energySet J n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (diagonalMass J u ν) atTop (𝓝 0) := by
  have hm (n : ℕ) : NullMeasurableSet (energySet J n) ν := by
    have hb : MeasurableSet {t | diagonalCost J u n t = 0} :=
      (diagonal_measurable J u hc n) (measurableSet_singleton 0)
    apply hb.nullMeasurableSet.congr
    filter_upwards [diagonal_detect J u hd Z hZ] with t ht
    exact propext (ht n).2
  have ant : Antitone (fun n => (energySet J n)ᶜ) :=
    fun _ _ h => Set.compl_subset_compl.mpr (energySet_mono J h)
  have ht := tendsto_measure_iInter_atTop (fun n => (hm n).compl) ant ⟨0,measure_ne_top _ _⟩
  have hz : ν (⋃ n, energySet J n)ᶜ = 0 := ae_iff.mp (full_energy_union J Z hZ)
  rw [Set.compl_iUnion] at hz
  rw [hz] at ht
  exact ⟨ht,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le _) (diagonal_le J u)⟩

include hd hc hZ in
theorem diagonal_threshold_iff :
    (∃ d : ℝ, 0 < d ∧ ∀ᵐ t ∂ν, fixedEnergy (Z t) d) ↔
      ∃ n, diagonalMass J u ν n = 0 := by
  have h (n : ℕ) : diagonalMass J u ν n = 0 ↔
      ∀ᵐ t ∂ν, fixedEnergy (Z t) ((n:ℝ)+1)⁻¹ := by
    rw [diagonalMass,lintegral_eq_zero_iff (diagonal_measurable J u hc n)]
    exact eventually_congr ((diagonal_detect J u hd Z hZ).mono (fun _ ht => (ht n).1))
  constructor
  · rintro ⟨d,hpos,hs⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n,(h n).mpr ?_⟩
    filter_upwards [hZ,hs] with t hz ht
    exact (fixed_energy_iff _ hz (by positivity)).mpr
      (lower_energy_zero (by simpa only [one_div] using hn.le) ht.2.2.2.1)
  · rintro ⟨n,hn⟩
    exact ⟨_,by positivity,(h n).mp hn⟩

#print axioms XuGap.NativeSchwartz.diagonal_detect
#print axioms XuGap.NativeSchwartz.diagonal_limit
#print axioms XuGap.NativeSchwartz.diagonal_threshold_iff
end XuGap.NativeSchwartz
