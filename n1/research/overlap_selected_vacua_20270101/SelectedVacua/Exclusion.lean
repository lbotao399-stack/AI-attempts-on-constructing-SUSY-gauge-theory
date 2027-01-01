import VacuumShare.Returns

/-! The recurrence test remains valid outside every measurable exclusion of cost less than the given integral lower bound. Subtract its indicator before using the crossing theorem. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)] {M η : ℝ}
  {f h : ℕ → ℝ → ℝ} {Q : ℝ → Prop}

theorem exclude (q : ∀ᵐ x ∂volume.restrict I, Q x) (m : 0 ≤ M)
    (a : ∀ i, IntegrableOn (f i) I) (b : ∀ i, IntegrableOn (h i) I)
    (d : ∀ i, ∀ᵐ x ∂volume.restrict I, f i x ≤ 1 ∧ 0 ≤ h i x)
    (u : ∀ᶠ i in atTop, η ≤ ∫ x in I, f i x) (v : ∀ i, (∫ x in I, h i x) ≤ M)
    {E : Set ℝ} (e : MeasurableSet E) (l : (volume.restrict I).real E < η) :
    ∃ x, Q x ∧ x ∉ E ∧ ∃ δ > (0 : ℝ), ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ n, δ < f (t n) x ∧ h (t n) x < 1/δ := by
  let r : ℝ → ℝ := E.indicator 1
  have hr : IntegrableOn r I := (integrable_const (1 : ℝ)).indicator e
  have nn (x) : 0 ≤ r x := by
    by_cases y : x ∈ E <;> simp [r,y]
  let F := fun i x => f i x - r x
  have B (i) : ∀ᵐ x ∂volume.restrict I, F i x ≤ 1 ∧ 0 ≤ h i x :=
    (d i).mono fun x z => ⟨(sub_le_self _ (nn x)).trans z.1,z.2⟩
  have H : ∀ᶠ i in atTop, η - (volume.restrict I).real E ≤ ∫ x in I, F i x := by
    filter_upwards [u] with i j
    unfold F r
    rw [integral_sub (a i) hr,integral_indicator_one e]
    exact sub_le_sub j le_rfl
  obtain ⟨x,⟨qx,fx⟩,δ,p,t,ht,s⟩ := cross (q.and (ae_all_iff.mpr d)) m (sub_pos.mpr l)
    (fun i => (a i).sub hr) b B H v
  refine ⟨x,qx,?_,δ,p,t,ht,fun n => ⟨(s n).1.trans_le (sub_le_self _ (nn x)),(s n).2⟩⟩
  intro xE
  have z := p.trans (s 0).1
  change 0 < f (t 0) x - r x at z
  rw [show r x = 1 by simp [r,xE]] at z
  exact not_lt_of_ge (fx (t 0)).1 (sub_pos.mp z)

end SelectedVacua

#print axioms SelectedVacua.exclude
