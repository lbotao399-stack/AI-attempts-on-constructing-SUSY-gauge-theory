import SectorGap.Bumps

/-!
# Shrinking a strip integral to a prescribed point

Only continuity near the chosen point is required. In particular the
kernel need not be continuous outside the open tube.
-/

noncomputable section
open scoped Topology SchwartzMap
open MeasureTheory Filter Function GoT Set

namespace SectorGap.Profiles

variable {k : ℕ}

theorem shrinks (x : E4) : ShrinksTo x fun n => test n x := by
  intro n
  refine ⟨fun y => ?_,?_,fun _ hy => small hy⟩
  · change 0 ≤ (((bump n x).normed volume y : ℝ) : ℂ).re ∧
      (((bump n x).normed volume y : ℝ) : ℂ).im = 0
    exact ⟨ContDiffBump.nonneg_normed _ _,rfl⟩
  · change (∫ y, (((bump n x).normed volume y : ℝ) : ℂ)) = 1
    rw [integral_complex_ofReal,ContDiffBump.integral_normed,Complex.ofReal_one]

theorem small_prod (x y : Fin k → E4) {m : ℕ} (h : prod x m y ≠ 0) :
    ∀ j, dist (y j) (x j) ≤ width m := by
  intro j
  have a : y j ∈ support ((bump m (x j)).normed volume) :=
    (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ _)
  rw [ContDiffBump.support_normed_eq] at a
  exact (Metric.mem_ball.mp a).le

theorem continuous_integral {x : Fin k → E4} {m : ℕ} {F : (Fin k → E4) → ℂ}
    (h : ∀ y : Fin k → E4, (∀ j, dist (y j) (x j) ≤ width m) → ContinuousAt F y) :
    Integrable fun y => (prod x m y : ℂ) * F y := by
  have zero (y : Fin k → E4) (e : y ∉ Metric.closedBall x (width m)) :
      (prod x m y : ℂ) * F y = 0 := by
    have z : prod x m y = 0 := by
      by_contra n
      exact e ((dist_pi_le_iff (width_pos m).le).2 (small_prod x y n))
    rw [z,Complex.ofReal_zero,zero_mul]
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 ?_)
    (HasCompactSupport.intro (isCompact_closedBall x (width m)) zero)
  intro y
  by_cases e : y ∈ Metric.closedBall x (width m)
  · apply ContinuousAt.mul _ (h y ((dist_pi_le_iff (width_pos m).le).1 e))
    have c : Continuous fun y : Fin k → E4 => (prod x m y : ℂ) := by
      simp only [← product]
      exact continuous_finset_prod _ fun i _ =>
        (test m (x i)).continuous.comp (continuous_apply i)
    exact c.continuousAt
  · refine (show ContinuousAt (fun _ : Fin k → E4 => (0:ℂ)) y from continuousAt_const).congr ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds e] with z hz
    exact (zero z hz).symm

theorem close_integral {x : Fin k → E4} {m : ℕ} {F : (Fin k → E4) → ℂ}
    {a : ℝ} {b : ℂ}
    (hc : ∀ y : Fin k → E4, (∀ j, dist (y j) (x j) ≤ width m) → ContinuousAt F y)
    (hm : ∀ y : Fin k → E4, (∀ j, dist (y j) (x j) ≤ width m) → ‖F y - b‖ ≤ a) :
    ‖(∫ y, (prod x m y : ℂ) * F y) - b‖ ≤ a := by
  have ib : (∫ y, (prod x m y : ℂ) * b) = b := by
    rw [integral_mul_const,integral_complex_ofReal,unit,Complex.ofReal_one,one_mul]
  have e : (∫ y, (prod x m y : ℂ) * F y) - b =
      ∫ y, (prod x m y : ℂ) * F y - (prod x m y : ℂ) * b := by
    have i : Integrable (fun y => (prod x m y : ℂ) * b) := (integrable x m).ofReal.mul_const _
    rw [integral_sub (continuous_integral hc) i,ib]
  rw [e]
  refine (norm_integral_le_of_norm_le ((integrable x m).mul_const a) ?_).trans_eq ?_
  · refine Eventually.of_forall fun y => ?_
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg x m y)]
    by_cases z : prod x m y = 0
    · simp [z]
    exact mul_le_mul_of_nonneg_left (hm y (small_prod x y z))
      (nonneg x m y)
  · rw [integral_mul_const,unit,one_mul]

theorem near {x : Fin k → E4} {F : (Fin k → E4) → ℂ}
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt F y) :
    Tendsto (fun m => ∫ y : Fin k → E4, (∏ j, test m (x j) (y j)) * F y)
      atTop (𝓝 (F x)) := by
  simp only [product]
  rw [Metric.tendsto_nhds]
  intro ε he
  have close : ∀ᶠ y in 𝓝 x, dist (F y) (F x) < ε / 2 :=
    h.self_of_nhds.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos he))
  filter_upwards [narrow h,narrow close] with m hc hm
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (close_integral hc ?_) (half_lt_self he)
  intro y hy
  simpa only [dist_eq_norm] using (hm y hy).le

end SectorGap.Profiles

#print axioms SectorGap.Profiles.shrinks
#print axioms SectorGap.Profiles.small_prod
#print axioms SectorGap.Profiles.continuous_integral
#print axioms SectorGap.Profiles.close_integral
#print axioms SectorGap.Profiles.near
