import SelectedVacua.Crossing

/-! Choose a Borel set on which all representatives are the actual readings. Predicates need only hold almost everywhere, with no assertion of measurability of the family of witnesses. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

variable {I : Set ℝ}
  {f h : ℕ → ℝ → ℝ} {Q : ℝ → Prop}

theorem common_set (q : ∀ᵐ x ∂volume.restrict I, Q x)
    (a : ∀ i, IntegrableOn (f i) I) (b : ∀ i, IntegrableOn (h i) I) :
    ∃ E : Set ℝ, MeasurableSet E ∧
      (∀ x ∈ E, Q x ∧ Returns f h x) ∧
      ∀ᵐ x ∂volume.restrict I, Returns f h x → x ∈ E := by
  let F := fun i => (a i).aemeasurable.mk (f i)
  let H := fun i => (b i).aemeasurable.mk (h i)
  have e : ∀ᵐ x ∂volume.restrict I, Q x ∧ (Returns f h x ↔ Returns F H x) := by
    filter_upwards [q,ae_all_iff.mpr (fun i => (a i).aemeasurable.ae_eq_mk),
      ae_all_iff.mpr (fun i => (b i).aemeasurable.ae_eq_mk)] with x hx a' b'
    change ∀ i, f i x = F i x at a'
    change ∀ i, h i x = H i x at b'
    unfold Returns
    exact ⟨hx,by simp only [a',b']⟩
  obtain ⟨U,j,m,n⟩ := exists_measurable_superset_of_null (ae_iff.mp e)
  have z : ∀ x ∉ U, Q x ∧ (Returns f h x ↔ Returns F H x) := fun _ p => Classical.byContradiction fun g => p (j g)
  refine ⟨{x | Returns F H x} \ U,
    (measurable_returns (fun i => (a i).aemeasurable.measurable_mk)
      (fun i => (b i).aemeasurable.measurable_mk)).diff m,
    fun x hx => ⟨(z x hx.2).1,(z x hx.2).2.mpr hx.1⟩,?_⟩
  have c : ∀ᵐ x ∂volume.restrict I, x ∉ U := by simpa [ae_iff] using n
  exact c.mono fun x w y => ⟨(z x w).2.mp y,w⟩

end SelectedVacua

#print axioms SelectedVacua.common_set
