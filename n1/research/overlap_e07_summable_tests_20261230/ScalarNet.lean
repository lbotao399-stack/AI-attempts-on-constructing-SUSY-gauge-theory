import BorelModes

/-!
# Uniform simple approximants for bounded Borel scalars

No topology or reference measure is needed on the parameter space.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

theorem simple_net {f : W → ℂ} (hf : Measurable f) {b ε : ℝ}
    (h : ∀ w, ‖f w‖ ≤ b) (he : 0 < ε) :
    ∃ g : SimpleFunc W ℂ, (∀ w, ‖g w‖ ≤ b) ∧ ∀ w, ‖f w - g w‖ < ε := by
  classical
  obtain ⟨s,hs,fin,sub⟩ := (isCompact_closedBall (0:ℂ) b).finite_cover_balls he
  have cover (a : Finset ℂ) (ha : (a : Set ℂ) ⊆ Metric.closedBall 0 b) :
      ∃ g : SimpleFunc W ℂ, (∀ w, ‖g w‖ ≤ b) ∧
        ∀ w, (∃ z ∈ a, ‖f w - z‖ < ε) → ‖f w - g w‖ < ε := by
    induction a using Finset.induction_on with
    | empty =>
      exact ⟨SimpleFunc.const W 0,fun w => by simpa using (norm_nonneg _).trans (h w),by simp⟩
    | @insert z a _ ih =>
      obtain ⟨g,hg,eg⟩ := ih (fun _ hx => ha (Finset.mem_insert_of_mem hx))
      have hz : ‖z‖ ≤ b := by simpa using ha (Finset.mem_insert_self _ _)
      let E := {w | ‖f w - z‖ < ε}
      have hm : MeasurableSet E := measurableSet_lt (hf.sub measurable_const).norm measurable_const
      refine ⟨SimpleFunc.piecewise E hm (SimpleFunc.const W z) g,?_,?_⟩
      · intro w
        by_cases e : w ∈ E <;> simp [SimpleFunc.piecewise_apply,e,hz,hg w]
      intro w hex
      by_cases e : w ∈ E
      · simpa [SimpleFunc.piecewise_apply,e] using (show ‖f w - z‖ < ε from e)
      rw [SimpleFunc.piecewise_apply, if_neg e]
      obtain ⟨t,ht,q⟩ := hex
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact (e q).elim
      exact eg w ⟨t,ht,q⟩
  obtain ⟨g,hg,eg⟩ := cover fin.toFinset (by simpa using hs)
  refine ⟨g,hg,fun w => eg w ?_⟩
  simpa [Metric.mem_ball,dist_eq_norm] using sub (show f w ∈ Metric.closedBall 0 b by simpa using h w)

#print axioms E07.Review.simple_net
end E07.Review
