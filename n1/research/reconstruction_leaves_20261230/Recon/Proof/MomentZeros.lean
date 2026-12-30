import Recon.Stmt.Moment

/-! # The zeros in a disk are taken out -/

noncomputable section
open scoped ENNReal ComplexConjugate Topology
open MeasureTheory Metric Set Filter

namespace Recon.Moment

theorem den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, Complex.norm_conj] at this
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem square (a z : ℂ) : ‖1 - conj a * z‖ ^ 2 = ‖z - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem extractZero : ExtractZero := by
  intro f ⟨df, bf⟩ a ha fa
  have a1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have dd : DifferentiableOn ℂ (dslope f a) (ball 0 1) := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr df
  let g (z : ℂ) : ℂ := (1 - conj a * z) * dslope f a z
  have dg : DifferentiableOn ℂ g (ball 0 1) := (DifferentiableOn.mul (by fun_prop) dd)
  refine ⟨g, ⟨dg, fun z hz => ?_⟩, fun z hz => ?_⟩
  · have z1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have lim : Tendsto (fun r : ℝ => √(1 + (1 - r ^ 2) / (r - ‖a‖) ^ 2)) (𝓝[<] 1) (𝓝 1) := by
      have : ContinuousAt (fun r : ℝ => √(1 + (1 - r ^ 2) / (r - ‖a‖) ^ 2)) 1 := by
        refine Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
        exact pow_ne_zero _ (by linarith)
      have k := this.tendsto
      simp only [one_pow, sub_self, zero_div, add_zero, Real.sqrt_one] at k
      exact k.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT (max_lt a1 z1)] with r hr
    have ra := (le_max_left ‖a‖ ‖z‖).trans_lt hr.1
    have rz := (le_max_right ‖a‖ ‖z‖).trans_lt hr.1
    have r0 : 0 < r := (norm_nonneg _).trans_lt ra
    have dc : DiffContOnCl ℂ g (ball 0 r) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ r0.ne']
      exact dg.mono (closedBall_subset_ball hr.2)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball dc (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.mpr rz))
    rw [frontier_ball _ r0.ne', mem_sphere_zero_iff_norm] at hw
    have wa : r - ‖a‖ ≤ ‖w - a‖ := by rw [← hw]; exact norm_sub_norm_le _ _
    have p : 0 < r - ‖a‖ := by linarith
    have ne : w ≠ a := fun h => by rw [h, sub_self, norm_zero] at wa; linarith
    have fw := bf w (mem_ball_zero_iff.mpr (hw.trans_lt hr.2))
    refine Real.le_sqrt_of_sq_le ?_
    have e : ‖g w‖ ^ 2 = ‖f w‖ ^ 2 * (‖1 - conj a * w‖ ^ 2 / ‖w - a‖ ^ 2) := by
      simp only [g]
      rw [dslope_of_ne _ ne, slope_def_field, fa, sub_zero, norm_mul, norm_div]; ring
    have n0 : 0 < ‖w - a‖ := p.trans_le wa
    rw [e, square, add_div, div_self (by positivity), hw]
    have r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.2]
    have q : (1 - ‖a‖ ^ 2) * (1 - r ^ 2) / ‖w - a‖ ^ 2 ≤ (1 - r ^ 2) / (r - ‖a‖) ^ 2 := by
      refine div_le_div₀ r2 ?_ (by positivity) (by gcongr)
      exact mul_le_of_le_one_left r2 (by nlinarith [norm_nonneg a])
    have q0 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - r ^ 2) / ‖w - a‖ ^ 2 :=
      div_nonneg (mul_nonneg (by nlinarith [norm_nonneg a]) r2) (by positivity)
    calc _ ≤ 1 * (1 + (1 - ‖a‖ ^ 2) * (1 - r ^ 2) / ‖w - a‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) fw) (by positivity)
      _ ≤ _ := by linarith
  · have k := den_ne a1 (mem_ball_zero_iff.mp hz)
    have s : (z - a) * dslope f a z = f z := by
      have := sub_smul_dslope f a z
      rwa [smul_eq_mul, fa, sub_zero] at this
    simp only [factor, g]
    rw [div_mul_eq_mul_div, eq_div_iff k, ← s]; ring

theorem factorization : Factorization := by
  have L : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have ind (N : ℕ) : ∀ f, Schur f → f 0 ≠ 0 → -Real.log ‖f 0‖ < N * Real.log (3 / 2) →
      ∃ (q : ℕ) (a : Fin q → ℂ) (g : ℂ → ℂ), Schur g ∧ (∀ i, ‖a i‖ ≤ 2 / 3) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = (∏ i, factor (a i) z) * g z) ∧ (∀ z ∈ closedBall (0 : ℂ) (2 / 3), g z ≠ 0) ∧
      q * Real.log (3 / 2) ≤ -Real.log ‖f 0‖ ∧ ‖f 0‖ ≤ ‖g 0‖ := by
    induction N with
    | zero =>
      intro f hf f0 h
      have := Real.log_nonpos (norm_nonneg _) (hf.2 0 (by simp))
      rw [Nat.cast_zero, zero_mul] at h; linarith
    | succ N ih =>
      intro f hf f0 h
      by_cases z : ∀ z ∈ closedBall (0 : ℂ) (2 / 3), f z ≠ 0
      · refine ⟨0, Fin.elim0, f, hf, fun i => i.elim0, fun z _ => by simp, z, ?_, le_rfl⟩
        have := Real.log_nonpos (norm_nonneg _) (hf.2 0 (by simp))
        simpa using this
      push_neg at z
      obtain ⟨a, ha, fa⟩ := z
      rw [mem_closedBall_zero_iff] at ha
      obtain ⟨g, hg, e⟩ := extractZero f hf a (mem_ball_zero_iff.mpr (by linarith)) fa
      have e0 : ‖f 0‖ = ‖a‖ * ‖g 0‖ := by rw [e 0 (by simp)]; simp [factor]
      have fp : 0 < ‖f 0‖ := norm_pos_iff.mpr f0
      have g0 : g 0 ≠ 0 := fun k => by rw [k, norm_zero, mul_zero] at e0; exact fp.ne' e0
      have gp : 0 < ‖g 0‖ := norm_pos_iff.mpr g0
      have le : 3 / 2 * ‖f 0‖ ≤ ‖g 0‖ := by rw [e0]; nlinarith
      have lg := Real.log_le_log (by positivity) le
      rw [Real.log_mul (by norm_num) fp.ne'] at lg
      obtain ⟨q, b, k, sk, hb, ek, k0, hq, hk⟩ := ih g hg g0 (by push_cast at h; linarith)
      refine ⟨q + 1, Fin.cons a b, k, sk, fun i => ?_, fun z hz => ?_, k0, ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using ha
        · simpa using hb i
      · rw [e z hz, ek z hz, Fin.prod_univ_succ]; simp [mul_assoc]
      · push_cast; linarith
      · linarith
  intro f hf f0
  obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log ‖f 0‖ / Real.log (3 / 2))
  exact ind N f hf f0 ((div_lt_iff₀ L).mp hN)

end Recon.Moment

#print axioms Recon.Moment.extractZero
#print axioms Recon.Moment.factorization
