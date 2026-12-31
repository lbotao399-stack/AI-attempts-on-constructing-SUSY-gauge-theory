import TargetUniformOrder.Ascoli

/-! Approximation of supported tests in the original weighted seminorms. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {K : Set X} [CompactSpace K] {s : Orders}

theorem distance_bound (hK : IsClosed K) {R : ℝ} (h₁ : 1 ≤ R)
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) {f g : TestSpace X} (hf : f ∈ testsOn K)
    (hg : g ∈ testsOn K) {ε : ℝ} (hε : 0 ≤ ε)
    (h : dist (bank K s f) (bank K s g) ≤ ε) :
    gauge s (f - g) ≤ R^(s.sup Prod.fst) * ε := by
  have hR' : 0 ≤ R := zero_le_one.trans h₁
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
  refine seminorm_le_of_support h₁ hR (f - g)
    (tsupport_sub_subset hK hf hg) (Finset.le_sup (f := Prod.fst) hi) hε ?_
  intro x hx
  have hd := (dist_le_pi_dist (bank K s f) (bank K s g) (⟨i,hi⟩ : s)).trans h
  have hx' := (BoundedContinuousFunction.dist_coe_le_dist ⟨x,hx⟩).trans hd
  rw [dist_eq_norm] at hx'
  rw [iteratedFDeriv_schwartz_sub]
  exact hx'

end
end TargetReconstruction.UniformOrder
