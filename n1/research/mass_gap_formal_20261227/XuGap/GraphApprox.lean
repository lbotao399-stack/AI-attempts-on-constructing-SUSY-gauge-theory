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

theorem FieldGraph.approx_error {t : ℝ} (ht : 0 < t) {x y z : H}
    (h : S.Rel x y) (k : S.Dual y z) : ‖y - S.approx t x‖ ≤ ‖z‖ / t := by
  rw [← eq_sub_of_add_eq (add_comm _ _ |>.trans (S.split h t)), S.effect_apply]
  exact (WithLp.norm_snd_le H _).trans ((le_div_iff₀' ht).mpr (S.dual_bound ht k))

theorem FieldGraph.adjoint_block {y z : H} (k : S.Dual y z) (t : ℝ) :
    adjoint (S.approx t) y = (S.proj t (graphPair z 0)).fst := by
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right, S.approx_apply, k _ _ (S.proj_mem t (graphPair x 0))]
  have h := S.proj_symm t (graphPair x 0) (graphPair z 0)
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  change ⟪(S.proj t (graphPair x 0)).fst,z⟫_ℂ + ⟪_,(0 : H)⟫_ℂ =
    ⟪x,(S.proj t (graphPair z 0)).fst⟫_ℂ + ⟪(0 : H),_⟫_ℂ at h
  simpa only [inner_zero_right,inner_zero_left,add_zero] using h

theorem FieldGraph.adjoint_error {t : ℝ} (ht : 0 < t) {y z w : H}
    (k : S.Dual y z) (h : S.Rel z w) : ‖z - adjoint (S.approx t) y‖ ≤ ‖w‖ / t := by
  have a := congrArg (fun u : GraphSpace H => u.fst)
    (S.proj_fix t _ (S.scaled_pair h t))
  rw [map_add, map_smul] at a
  change (t : ℂ) • (S.proj t (graphPair z 0)).fst + (S.proj t (graphPair 0 w)).fst =
    (t : ℂ) • z + 0 at a
  rw [add_zero, ← S.adjoint_block k] at a
  have b := eq_sub_of_add_eq (add_comm _ _ |>.trans a)
  rw [← smul_sub] at b
  have hs := (WithLp.norm_fst_le H _).trans
    ((S.proj_norm t (graphPair 0 w)).trans_eq (graphPair_right w))
  rw [b, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hs
  exact (le_div_iff₀' ht).mpr hs

theorem FieldGraph.local_approximation {x y z v w u : H} (hx : S.Rel x y)
    (hy : S.Dual y z) (hv : S.Dual v w) (hw : S.Rel w u) {ε : ℝ} (he : 0 < ε) :
    ∃ A : H →L[ℂ] H, ‖y - A x‖ ≤ ε ∧ ‖w - adjoint A v‖ ≤ ε ∧
      ∀ U V, S.Stable U V → S.Stable (adjoint U) (adjoint V) →
        ∀ a, A (U a) = V (A a) := by
  let t := (1 + ‖z‖ + ‖u‖) / ε
  have ht : 0 < t := by unfold t; positivity
  have ht' : ε * t = 1 + ‖z‖ + ‖u‖ := mul_div_cancel₀ _ he.ne'
  refine ⟨S.approx t, (S.approx_error ht hx hy).trans ?_,
    (S.adjoint_error ht hv hw).trans ?_, fun _ _ h k a => (S.local_blocks t h k a).2⟩
  · exact (div_le_iff₀ ht).mpr (by linarith [norm_nonneg u])
  · exact (div_le_iff₀ ht).mpr (by linarith [norm_nonneg z])

#print axioms XuGap.FieldGraph.scaled_pair
#print axioms XuGap.FieldGraph.split
#print axioms XuGap.FieldGraph.cut_error
#print axioms XuGap.FieldGraph.approx_error
#print axioms XuGap.FieldGraph.adjoint_block
#print axioms XuGap.FieldGraph.adjoint_error
#print axioms XuGap.FieldGraph.local_approximation

end XuGap
