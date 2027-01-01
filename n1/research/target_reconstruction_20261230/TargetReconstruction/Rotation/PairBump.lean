import TargetReconstruction.Rotation.PairBase

/-! # Small test functions with polynomial seminorm bounds -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

abbrev sem (s : Finset (ℕ × ℕ)) := s.sup (schwartzSeminormFamily ℂ Space ℂ)

private lemma dilation (f : Test) (s : Finset (ℕ × ℕ)) {L : ℝ} (hL : 1 ≤ L)
    (g : Test) (hg : ∀ x, g x = f (L • x)) :
    sem s g ≤ sem s f * L ^ (s.sup Prod.snd) := by
  have hL' : 0 < L := by linarith
  have pos := apply_nonneg (sem s) f
  apply Seminorm.finset_sup_apply_le (by positivity)
  rintro ⟨k,n⟩ h
  have le : SchwartzMap.seminorm ℂ k n f ≤ sem s f :=
    (Finset.le_sup (f := schwartzSeminormFamily ℂ Space ℂ) h) f
  apply SchwartzMap.seminorm_le_bound ℂ k n g (by positivity)
  intro x
  let A := L • ContinuousLinearMap.id ℝ Space
  have a : ‖A‖ = L := by simp [A, norm_smul, abs_of_pos hL']
  have b : ‖x‖ ≤ ‖A x‖ := by
    simp only [A, _root_.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos hL']
    exact le_mul_of_one_le_left (norm_nonneg x) hL
  rw [show (g : Space → ℂ) = f ∘ A from funext hg, A.iteratedFDeriv_comp_right
    (f.smooth ⊤) x (i := n) (mod_cast le_top)]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) b k)
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul ((SchwartzMap.le_seminorm ℂ k n f _).trans le)
  · simp only [a, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_right₀ hL (Finset.le_sup (f := Prod.snd) h)
  · positivity
  · exact pos

structure Bump (h : Test) (L : ℝ) : Prop where
  compact : HasCompactSupport h
  real : ∀ x, h x = ((h x).re : ℂ)
  pos : ∀ x, 0 ≤ (h x).re
  small : ∀ x ∈ tsupport h, ‖x‖ * L ≤ 1/4
  mass : ∫ x, (h x).re = (L^4)⁻¹

lemma bumps (s : Finset (ℕ × ℕ)) : ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : ℝ, 1 ≤ L → ∃ h, Bump h L ∧ sem s h ≤ C * L^N := by
  let b : ContDiffBump (0 : Space) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have hc : HasCompactSupport (fun x => (b.normed volume x : ℂ)) :=
    b.hasCompactSupport_normed.comp_left (g := Complex.ofReal) ofReal_zero
  have hd : ContDiff ℝ ∞ fun x => (b.normed volume x : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  let f := hc.toSchwartzMap hd
  refine ⟨s.sup Prod.snd, sem s f, apply_nonneg (sem s) _, ?_⟩
  intro L hL
  have hL' : 0 < L := by linarith
  have ck := hc.comp_smul hL'.ne'
  let g := ck.toSchwartzMap (hd.comp (show ContDiff ℝ ∞ (fun x : Space => L • x) by fun_prop))
  have ge (x : Space) : g x = (b.normed volume (L • x) : ℂ) := rfl
  refine ⟨g, ⟨ck,?_,?_,?_,?_⟩, dilation f s hL g (fun _ => rfl)⟩
  · intro x; rw [ge, ofReal_re]
  · intro x; rw [ge, ofReal_re]; exact b.nonneg_normed _
  · intro x hx
    have hs : L • x ∈ tsupport (b.normed volume) := by
      apply tsupport_comp_subset_preimage (b.normed volume)
        (f := fun x : Space => L • x) (by fun_prop)
      apply closure_mono _ hx
      intro y hy
      change g y ≠ 0 at hy
      rw [ge] at hy
      exact fun h => hy (by rw [show b.normed volume (L • y) = 0 from h,ofReal_zero])
    rw [b.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hL', mul_comm] at hs
    exact hs
  · simp only [ge,ofReal_re]
    rw [Measure.integral_comp_smul, b.integral_normed]
    simp [Space, abs_of_nonneg (show 0 ≤ (L ^ 4)⁻¹ by positivity)]

lemma small_time {h : Test} {L ε : ℝ} (b : Bump h L) (hL : 1 ≤ L)
    (he : 1 ≤ ε * L) : ∀ x ∈ tsupport h, |x 3| ≤ ε/2 := by
  intro x hx
  apply le_of_mul_le_mul_right _ (show 0 < L by linarith)
  have d : |x 3| ≤ ‖x‖ := PiLp.norm_apply_le x 3
  nlinarith [b.small x hx]

end
end TargetReconstruction.Rotation.Pair
