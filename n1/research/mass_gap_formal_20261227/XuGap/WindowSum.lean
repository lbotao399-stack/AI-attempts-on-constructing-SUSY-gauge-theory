import XuGap.SpinGrowth
import XuGap.LevelIntegral

/-!
# Summing the restricted shells before removing the mass window

The mean estimate on a fixed difference and the bound on a tail
are sequential in the shell index. No uniformity in levels for a
moving annulus and no convergence at each individual level enter.
-/
noncomputable section
open Real Filter Topology MeasureTheory
namespace XuGap
variable {Λ : Type*} {V : Λ → Type*} [∀ l, NormedAddCommGroup (V l)]

theorem meanSmall_telescope (a : ∀ l, ℕ → ℕ → V l) (d : ℕ → ℝ)
    (hd : ∀ j, 0 < d j)
    (step : ∀ k, MeanSmall (fun l j => ‖a l j k - a l j (k+1)‖ / d j))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ᶠ j in atTop, ∀ l, ‖a l j k‖ / d j ≤ ε) :
    MeanSmall (fun l j => ‖a l j 0‖ / d j) := by
  have h (k : ℕ) : MeanSmall (fun l j => ‖a l j 0 - a l j k‖ / d j) := by
    induction k with
    | zero => simpa using (meanSmall_zero (Λ := Λ))
    | succ k ih =>
      refine MeanSmall.compare (fun _ j => div_nonneg (norm_nonneg _) (hd j).le)
        (ih.add (step k)) (Eventually.of_forall fun j l => ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (hd j).le
  apply MeanSmall.approx (fun _ j => div_nonneg (norm_nonneg _) (hd j).le)
  intro ε he
  obtain ⟨k,hk⟩ := tail ε he
  refine ⟨_,h k,?_⟩
  filter_upwards [hk] with j hj
  intro l
  apply le_trans _ (add_le_add (hj l) le_rfl)
  rw [← add_div,add_comm]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mp (norm_sub_norm_le (a l j 0) (a l j k))) (hd j).le

theorem MeanSmall.bounded_square {f : Λ → ℕ → ℝ} {C : ℝ} (h : MeanSmall f)
    (hc : 0 ≤ C) (hb : ∀ᶠ j in atTop, ∀ l, f l j ^ 2 ≤ C) :
    MeanSmall (fun l j => f l j ^ 2) := by
  refine MeanSmall.compare (fun _ _ => sq_nonneg _) (h.mul (show 0 ≤ √C by positivity)) ?_
  filter_upwards [hb] with j hj
  intro l
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((Real.le_sqrt (h.1 _ _) hc).mpr (hj l)) (h.1 l j)

def spinScale (E : ℝ) := E^4 * √E

theorem spinScale_pos {E : ℝ} (he : 0 < E) : 0 < spinScale E := by
  unfold spinScale
  positivity

theorem spinScale_sq {E : ℝ} (he : 0 < E) : spinScale E ^ 2 = E^9 := by
  rw [spinScale,mul_pow,sq_sqrt he.le]
  ring

variable [∀ l, InnerProductSpace ℂ (V l)] {μ : Λ → Measure (ℝ × Spatial)}
    {C K r : ℝ} {F : ∀ l, SpinTriple → ℝ → V l} {i : SpinTriple} {star : Bool}

theorem SpinVacuum.mean_of_window (S : SpinVacuum μ C r F i star) (hk : 0 < K)
    (W : ∀ l, ℝ → ℕ → V l →L[ℂ] V l)
    (contract : ∀ l b n, ‖W l b n‖ ≤ 1)
    (read : ∀ l b, 0 < b → ‖F l i b‖^2 = (μ l).real (futureCap b))
    (slice : ∀ l b n, 0 < b → ‖W l b n (F l i b)‖^2 =
      (μ l).real (futureCap b ∩ massSlice b n))
    (inner : ∀ n : ℕ, 0 < n → MeanSmall (fun l j =>
      ‖W l (K*trialEnergy j) n (F l i (K*trialEnergy j))‖ / spinScale (K*trialEnergy j))) :
    MeanSmall (fun l j => ‖F l i (K*trialEnergy j)‖ / spinScale (trialEnergy j)) := by
  have hp (j : ℕ) := mul_pos hk (trialEnergy_pos j)
  refine S.mean hk (fun l j => read l _ (hp j)) ?_
  intro n hn
  have hl : Tendsto (fun j => K*trialEnergy j) atTop (𝓝 0) := by
    simpa only [mul_zero] using trialEnergy_limit.const_mul K
  have h : ∀ᶠ j in atTop, ∀ l, (‖W l (K*trialEnergy j) n (F l i (K*trialEnergy j))‖ /
      spinScale (K*trialEnergy j)) ^ 2 ≤ C := by
    filter_upwards [hl.eventually (gt_mem_nhds S.radius)] with j hj
    intro l
    rw [div_pow,spinScale_sq (hp j),div_le_iff₀ (pow_pos (hp j) _)]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (S.bound l i _ (hp j) (le_of_lt hj))
    exact ((W l _ n).le_of_opNorm_le (contract l _ n) _).trans_eq (one_mul _)
  simpa only [div_pow,slice _ _ _ (hp _),spinScale_sq (hp _)] using
    (inner n hn).bounded_square S.nonneg h

#print axioms XuGap.meanSmall_telescope
#print axioms XuGap.MeanSmall.bounded_square
#print axioms XuGap.spinScale_pos
#print axioms XuGap.spinScale_sq
#print axioms XuGap.SpinVacuum.mean_of_window
end XuGap
