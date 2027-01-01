import TargetPlaneJets.BoxDerivative

/-! Common top and bottom derivative bounds over a compact parameter set. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
theorem uniform_size {P : Type*} [TopologicalSpace P] {S : Set P}
    (s : IsCompact S) {f : P → Test d} (h : Continuous f) (m : ℕ) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ p ∈ S, Size m (f p) Y := by
  have v (i : ℕ) : ∃ C : ℝ, ∀ p ∈ S, SchwartzMap.seminorm ℂ 0 i (f p) ≤ C := by
    have a := ((schwartz_withSeminorms ℂ (Chart d) ℂ).continuous_seminorm (0,i)).comp h
    obtain ⟨C,e⟩ := s.exists_bound_of_continuousOn a.continuousOn
    exact ⟨C,fun p t => le_trans (le_abs_self _) (e p t)⟩
  obtain ⟨A,l⟩ := v 0
  obtain ⟨B,r⟩ := v m
  refine ⟨max 0 (max A B),le_max_left _ _,fun p t => ⟨le_max_left _ _,?_,?_⟩⟩
  · exact fun x => (SchwartzMap.norm_le_seminorm ℂ _ x).trans
      ((l p t).trans ((le_max_left _ _).trans (le_max_right _ _)))
  intro x
  have y := SchwartzMap.le_seminorm ℂ 0 m (f p) x
  rw [pow_zero,one_mul] at y
  exact y.trans ((r p t).trans ((le_max_right _ _).trans (le_max_right _ _)))

end
end TargetPlaneJets

#print axioms TargetPlaneJets.uniform_size
