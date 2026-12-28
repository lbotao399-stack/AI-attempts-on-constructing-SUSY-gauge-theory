import XuGap.AverageOperator
import XuGap.AffiliatedScale
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem actualAverage_graphStable (S : JointSpectrum H) (r : ℝ) (A B : H →L[ℂ] H)
    (f : TimeTest) (Q : FieldGraph H)
    (h : ∀ t, f t ≠ 0 → Q.Stable (S.timeOrbit r A t) (S.timeOrbit r B t)) :
    Q.Stable (S.average r A f) (S.average r B f) := by
  intro x y hxy
  change graphPair (S.average r A f x) (S.average r B f y) ∈ Q.space
  have hc := Q.closed.submodule_topologicalClosure_eq
  rw [← hc, ← Q.space.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  · intro z hz
    rw [WithLp.prod_inner_apply]
    change ⟪z.fst,S.average r A f x⟫_ℂ + ⟪z.snd,S.average r B f y⟫_ℂ = 0
    rw [S.average_inner, S.average_inner, ← integral_add (S.weak_int r A f z.fst x)
      (S.weak_int r B f z.snd y)]
    apply integral_eq_zero_of_ae
    filter_upwards with t
    by_cases ht : f t = 0
    · simp [ht]
    · have hz' := (Submodule.mem_orthogonal _ _).mp hz _ (h t ht x y hxy)
      have hi := inner_eq_zero_symm.mp hz'
      rw [WithLp.prod_inner_apply] at hi
      change ⟪z.fst,S.timeOrbit r A t x⟫_ℂ+⟪z.snd,S.timeOrbit r B t y⟫_ℂ=0 at hi
      rw [← mul_add,hi,mul_zero]
      rfl

#print axioms XuGap.actualAverage_graphStable
end XuGap
