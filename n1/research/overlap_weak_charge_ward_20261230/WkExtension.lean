import GoT.Lib.Band

/-!
# Compact smooth spacetime extensions of a single time function
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem time_extension {η : ℝ → ℂ} (c : ContDiff ℝ ∞ η)
    {K : Set E4} (k : IsCompact K) :
    ∃ g : Test, HasCompactSupport g ∧ (∀ x, η (x 0) = 0 → g x = 0) ∧
      ∀ x ∈ K, g x = η (x 0) := by
  obtain ⟨b,u,_,l,_⟩ := Band.exists_cutoff k isOpen_univ (Set.subset_univ _)
  have a : ContDiff ℝ ∞ (fun x : E4 => η (x 0)) :=
    c.comp (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).contDiff
  have s : HasCompactSupport (fun x : E4 => b x * η (x 0)) := u.mul_right
  refine ⟨s.toSchwartzMap (b.smooth'.mul a),s,fun x e => ?_,fun x hx => ?_⟩
  · change b x * η (x 0) = 0
    rw [e,mul_zero]
  · change b x * η (x 0) = _
    rw [((eventually_nhdsSet_iff_forall.mp l) x hx).self_of_nhds, one_mul]

theorem in_ball {x : E4} {r t : ℝ} (a : |x 0| ≤ t) (b : spaceSq x ≤ r^2) :
    x ∈ Metric.closedBall (0 : E4) (√(t^2+r^2)) := by
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs,sq_abs]
  exact add_le_add (by nlinarith [abs_nonneg (x 0),sq_abs (x 0)]) b

#print axioms WeakWard.time_extension
#print axioms WeakWard.in_ball
end WeakWard
