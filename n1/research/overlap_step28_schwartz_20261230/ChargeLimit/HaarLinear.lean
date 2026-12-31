import ChargeLimit.HaarMean

/-! Elementary calculus of the retained scalar law. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

variable {c : SU2 → ℝ}

lemma mean_mul (β : ℝ) (c : SU2 → ℝ) (a : ℝ) (g : Retained N → ℝ) :
    mean β c (fun X => a * g X) = a * mean β c g := by
  simp only [mean,mul_assoc,integral_const_mul,mul_div_assoc]

lemma mean_mul_right (β : ℝ) (c : SU2 → ℝ) (g : Retained N → ℝ) (a : ℝ) :
    mean β c (fun X => g X * a) = mean β c g * a := by
  simpa only [mul_comm a] using mean_mul β c a g

lemma integrable_mean (β : ℝ) (hc : IsCutoff c) {g : Retained N → ℝ} (hg : Continuous g) :
    Integrable (fun X => g X * vacuum β c X) (product N) :=
  (hg.mul (vacuum_cont N β hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mean_sum {I : Type} [Fintype I] (β : ℝ) (hc : IsCutoff c)
    {g : I → Retained N → ℝ} (hg : ∀ i, Continuous (g i)) :
    mean β c (fun X => ∑ i, g i X) = ∑ i, mean β c (g i) := by
  simp only [mean,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_mean β hc (hg i)),Finset.sum_div]

lemma mean_mono (β : ℝ) (hc : IsCutoff c) {g h : Retained N → ℝ}
    (hg : Continuous g) (hh : Continuous h) (he : ∀ X, vacuum β c X ≠ 0 → g X ≤ h X) :
    mean β c g ≤ mean β c h := by
  refine div_le_div_of_nonneg_right
    (integral_mono (integrable_mean β hc hg) (integrable_mean β hc hh) ?_)
      (mass_pos _ _ hc).le
  intro X
  by_cases hv : vacuum β c X = 0
  · simp [hv]
  exact mul_le_mul_of_nonneg_right (he X hv) (vacuum_nonneg _ hc X)

end ChargeLimit.Haar
