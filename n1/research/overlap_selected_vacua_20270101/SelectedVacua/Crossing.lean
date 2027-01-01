import VacuumShare.Returns

/-! A countable description of simultaneous recurrence with a positive margin and bounded cost. The margin can depend on the point. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)] {M η : ℝ}
  {f h : ℕ → ℝ → ℝ} {Q : ℝ → Prop}

def Returns (f h : ℕ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ t : ℕ → ℕ, StrictMono t ∧
    ∀ n, δ < f (t n) x ∧ h (t n) x < 1/δ

theorem countable_margins (x : ℝ) : Returns f h x ↔
    ∃ k : ℕ, ∃ᶠ i in atTop, 1 / ((k : ℝ) + 1) < f i x ∧ h i x < (k : ℝ) + 1 := by
  constructor
  · rintro ⟨δ,p,t,ht,e⟩
    obtain ⟨k,j⟩ := exists_nat_one_div_lt p
    have a : 1/δ < (k : ℝ)+1 := by
      rw [one_div] at j ⊢
      exact (inv_lt_comm₀ (by positivity : 0 < (k : ℝ) + 1) p).mp j
    exact ⟨k,frequently_atTop.mpr fun i =>
      ⟨t i,ht.id_le i,j.trans (e i).1,(e i).2.trans a⟩⟩
  rintro ⟨k,z⟩
  obtain ⟨t,ht,e⟩ := extraction_of_frequently_atTop z
  exact ⟨1 / ((k : ℝ) + 1),by positivity,t,ht,fun n =>
    ⟨(e n).1,by simpa only [one_div_one_div] using (e n).2⟩⟩

theorem measurable_returns (hf : ∀ i, Measurable (f i)) (hh : ∀ i, Measurable (h i)) :
    MeasurableSet {x | Returns f h x} := by
  have e : {x | Returns f h x} =
      ⋃ k : ℕ, ⋂ m : ℕ, ⋃ i ≥ m, {x | 1 / ((k : ℝ) + 1) < f i x ∧ h i x < (k : ℝ) + 1} := by
    ext x
    simp only [mem_setOf_eq,countable_margins,frequently_atTop,mem_iUnion,mem_iInter,exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (measurableSet_lt measurable_const (hf i)).inter (measurableSet_lt (hh i) measurable_const)

end SelectedVacua

#print axioms SelectedVacua.countable_margins
#print axioms SelectedVacua.measurable_returns
