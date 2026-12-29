import VacuumRank.Sectors

/-! Passage from one signed observable to a joint vacuum event.
The sector that survives can depend on the cutoff. -/

namespace VacuumRank

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

theorem surviving_sector (V : ℕ → Ω → ℂ) (Z Y : Ω → ℂ) {g : ℝ}
    (hv : ∀ i ≤ k, Integrable (V i) μ) (hy : Integrable Y μ)
    (hz : ∀ x, (∑ i ∈ Finset.range (k+1), V i x) = Z x)
    (hg : (∫ x, ‖Y x - Z x‖ ∂μ) + ((k:ℝ)+1)*g ≤ ‖∫ x, Y x ∂μ‖) :
    ∃ i ≤ k, g ≤ ‖∫ x, V i x ∂μ‖ := by
  have hi : ∀ i ∈ Finset.range (k+1), Integrable (V i) μ :=
    fun i h => hv i (Nat.le_of_lt_succ (Finset.mem_range.mp h))
  have he : (fun x => ∑ i ∈ Finset.range (k+1), V i x) = Z := funext hz
  have hZ : Integrable Z μ := he ▸ integrable_finset_sum _ hi
  have h1 : ‖∫ x, Y x ∂μ‖ - ‖∫ x, Z x ∂μ‖ ≤ ∫ x, ‖Y x - Z x‖ ∂μ := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← integral_sub hy hZ]
    exact norm_integral_le_integral_norm _
  have h2 : (∑ _ ∈ Finset.range (k+1), g) ≤ ∑ i ∈ Finset.range (k+1), ‖∫ x, V i x ∂μ‖ := by
    refine le_trans ?_ (norm_sum_le _ _)
    rw [← integral_finset_sum _ hi]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hz]
    linarith
  obtain ⟨i, hi', hv'⟩ := Finset.exists_le_of_sum_le ⟨0, by simp⟩ h2
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi'), hv'⟩

variable {ι S : Type} [Fintype ι] [Fintype S] [IsFiniteMeasure μ]
  (P : Split Ω ι S k) (R T : ℝ)

/-- A lower bound using both ranks simultaneously and paying the soft
inverse power only for the number of soft pairs that actually occur. -/
theorem joint_law {Y : Ω → ℂ} {g C : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hw : ∀ x, ∑ z, ‖P.weight x z‖ ≤ C)
    (hA : ∀ i ≤ k, MeasurableSet (joint P i))
    (hV : ∀ i ≤ k, Integrable (sector P R T i) μ) (hY : Integrable Y μ)
    (hg : (∫ x, ‖Y x - assembled P R T x‖ ∂μ) + ((k:ℝ)+1)*g ≤ ‖∫ x, Y x ∂μ‖) :
    ∃ i ≤ k, g ≤ ‖∫ x, sector P R T i x ∂μ‖ ∧
      ‖∫ x, sector P R T i x ∂μ‖ ≤ μ.real (joint P i) * sectorCost k i C R T := by
  obtain ⟨i, hi, hs⟩ := surviving_sector _ _ _ hV hY (sectors_sum P R T) hg
  refine ⟨i, hi, hs, ?_⟩
  have hh := vacuum_bound (hA i hi) (hV i hi) (hV i hi)
    (fun x _ => sector_le P R T hR hT i hi x (hw x)) (support_joint P R T i hi)
  simpa using hh

end VacuumRank

#print axioms VacuumRank.surviving_sector
#print axioms VacuumRank.joint_law
