import SelectedVacua.CommonSet
import SelectedVacua.Exclusion

/-! No loss in the integral bound. Any measurable exclusion smaller than the putative bound misses a recurrent point in the common set. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)] {M η : ℝ}
  {f h : ℕ → ℝ → ℝ} {Q : ℝ → Prop}

theorem area (q : ∀ᵐ x ∂volume.restrict I, Q x) (m : 0 ≤ M)
    (a : ∀ i, IntegrableOn (f i) I) (b : ∀ i, IntegrableOn (h i) I)
    (d : ∀ i, ∀ᵐ x ∂volume.restrict I, f i x ≤ 1 ∧ 0 ≤ h i x)
    (u : ∀ᶠ i in atTop, η ≤ ∫ x in I, f i x)
    (v : ∀ i, (∫ x in I, h i x) ≤ M) :
    ∃ E : Set ℝ, MeasurableSet E ∧ η ≤ (volume.restrict I).real E ∧
      ∀ x ∈ E, Q x ∧ Returns f h x := by
  obtain ⟨E,e,w,l⟩ := common_set q a b
  refine ⟨E,e,le_of_not_gt fun j => ?_,w⟩
  obtain ⟨x,p,n,k⟩ := exclude l m a b d u v e j
  exact n (p k)

omit [IsFiniteMeasure (volume.restrict I)] in
theorem volume_of_subset {E : Set ℝ} (s : E ⊆ I) (e : MeasurableSet E)
    (w : η ≤ (volume.restrict I).real E) : η ≤ volume.real E := by
  rwa [measureReal_def,Measure.restrict_apply e,inter_eq_self_of_subset_left s,
    ← measureReal_def] at w

end SelectedVacua

#print axioms SelectedVacua.area
#print axioms SelectedVacua.volume_of_subset
