import XuGap.GraphCutoff

/-!
# Bounded local approximation of a field and its adjoint

The graph formulas give rates on the common invariant smooth domain.
The residual estimate only uses membership in the graph, so the
separation step does not need a bound on a second field application.
-/

noncomputable section

open scoped InnerProductSpace

open ContinuousLinearMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : FieldGraph H)

omit [CompleteSpace H] in
theorem FieldGraph.scaled_pair {x y : H} (h : S.Rel x y) (t : ℝ) :
    (t : ℂ) • graphPair x 0 + graphPair 0 y ∈ S.scaledGraph t := by
  change S.Rel ((t : ℂ) • x + 0) ((t : ℂ) • ((t : ℂ) • (0 : H) + y))
  rw [add_zero, smul_zero, zero_add]
  exact S.space.smul_mem (t : ℂ) h

theorem FieldGraph.split {x y : H} (h : S.Rel x y) (t : ℝ) :
    S.approx t x + S.effect t y = y := by
  have a := congrArg (fun u : GraphSpace H => u.snd)
    (S.proj_fix t _ (S.scaled_pair h t))
  rw [map_add, map_smul] at a
  change S.approx t x + S.effect t y = (t : ℂ) • (0 : H) + y at a
  rwa [smul_zero, zero_add] at a

theorem FieldGraph.cut_error {t : ℝ} (ht : 0 < t) {x y : H} (h : S.Rel x y) :
    ‖y - S.effect t y‖ ≤ t * ‖x‖ := by
  rw [← eq_sub_of_add_eq (S.split h t), S.approx_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  apply mul_le_mul_of_nonneg_left _ ht.le
  exact (WithLp.norm_snd_le H _).trans ((S.proj_norm t _).trans_eq (graphPair_left x))

end XuGap
