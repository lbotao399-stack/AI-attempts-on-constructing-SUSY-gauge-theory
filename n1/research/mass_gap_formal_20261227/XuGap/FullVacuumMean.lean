import XuGap.RimPower

/-!
# From the interior estimates to the full vacuum column in mean

First choose a small relative boundary layer, then pass to blocks
for this fixed layer, so there is no moving lower edge in the
invariant mass comparison.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
namespace XuGap
variable {Λ : Type*} {μ : Λ → Measure (ℝ × Spatial)} {p q : ℕ} {C r : ℝ}

theorem cap_comparison (μ : Measure (ℝ × Spatial)) {b : ℝ} (n : ℕ) :
    μ.real (futureCap b) ≤ μ.real (rimCap b n) + μ.real (futureCap b ∩ massSlice b n) := by
  have sub : rimCap b n ∪ (futureCap b ∩ massSlice b n) ⊆ futureCap b :=
    union_subset (fun _ hx => hx.1) inter_subset_left
  exact (congrArg μ.real (Set.Subset.antisymm (future_split b n) sub)).trans_le
    (measureReal_union_le _ _)

theorem BoostGrowth.full_mean {d : ℕ} (h : BoostGrowth μ p q C r)
    (hp : p = q+3+d) (hd : 0 < d) (hc : 0 ≤ C) (hr : 0 < r)
    {K : ℝ} (hk : 0 < K)
    (inner : ∀ n : ℕ, 0 < n → MeanSmall (fun l j =>
      (μ l).real (futureCap (K*trialEnergy j) ∩ massSlice (K*trialEnergy j) n) /
        (K*trialEnergy j)^p)) :
    MeanSmall (fun l j => (μ l).real (futureCap (K*trialEnergy j))/(K*trialEnergy j)^p) := by
  refine MeanSmall.approx (fun _ j => div_nonneg measureReal_nonneg
    (pow_pos (mul_pos hk (trialEnergy_pos j)) _).le) ?_
  intro ε he
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^d) atTop atTop :=
    (tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 27*C*3^p/(n:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  obtain ⟨n,hn,hc'⟩ := ((eventually_gt_atTop 0).and (hl.eventually (gt_mem_nhds he))).exists
  refine ⟨_,inner n hn,?_⟩
  have hw : Tendsto (fun j => 3*(K*trialEnergy j)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      ((trialEnergy_limit.const_mul K).const_mul 3).div_const (n:ℝ)
  filter_upwards [hw.eventually (gt_mem_nhds hr)] with j hj
  intro l
  have hb := mul_pos hk (trialEnergy_pos j)
  have hu := div_le_div_of_nonneg_right (cap_comparison (μ l) (b := K*trialEnergy j) n)
    (pow_pos hb p).le
  rw [add_div] at hu
  exact hu.trans (add_le_add ((h.rim_ratio hp hc hn l hb (le_of_lt hj)).trans
    (le_of_lt hc')) le_rfl)

/-- Turn squared spectral mass into a point-field estimate, with
K kept fixed. The denominator in the conclusion uses e_j, not K e_j. -/
theorem full_column_mean {K : ℝ} (hk : 0 < K) {m : ℕ}
    (h : MeanSmall (fun l j => (μ l).real (futureCap (K*trialEnergy j)) /
      (K*trialEnergy j)^(2*m)))
    (u : Λ → ℕ → ℝ) (hu : ∀ l j, 0 ≤ u l j)
    (read : ∀ l j, u l j ^ 2 = (μ l).real (futureCap (K*trialEnergy j))) :
    MeanSmall (fun l j => u l j/trialEnergy j^m) := by
  apply MeanSmall.of_square (fun l j => div_nonneg (hu l j) (pow_pos (trialEnergy_pos j) _).le)
  refine MeanSmall.compare (fun _ _ => sq_nonneg _)
    (h.mul (pow_pos hk (2*m)).le) (Eventually.of_forall fun j l => ?_)
  have he := trialEnergy_pos j
  rw [div_pow,read,← pow_mul,Nat.mul_comm m 2,mul_pow]
  exact le_of_eq (by field_simp; ring)

theorem curl_column_mean {K : ℝ} (hk : 0 < K)
    (h : MeanSmall (fun l j => (μ l).real (futureCap (K*trialEnergy j)) /
      (K*trialEnergy j)^9))
    (u : Λ → ℕ → ℝ) (hu : ∀ l j, 0 ≤ u l j)
    (read : ∀ l j, u l j ^ 2 = (μ l).real (futureCap (K*trialEnergy j))) :
    MeanSmall (fun l j => u l j/(trialEnergy j^4 * √(trialEnergy j))) := by
  apply MeanSmall.of_square
  · intro l j
    have := trialEnergy_pos j
    exact div_nonneg (hu l j) (by positivity)
  refine MeanSmall.compare (fun _ _ => sq_nonneg _)
    (h.mul (pow_pos hk 9).le) (Eventually.of_forall fun j l => ?_)
  have he := trialEnergy_pos j
  rw [div_pow,read,mul_pow,Real.sq_sqrt he.le,mul_pow K]
  exact le_of_eq (by field_simp; ring)

#print axioms XuGap.curl_column_mean
#print axioms XuGap.cap_comparison
#print axioms XuGap.BoostGrowth.full_mean
#print axioms XuGap.full_column_mean
end XuGap
