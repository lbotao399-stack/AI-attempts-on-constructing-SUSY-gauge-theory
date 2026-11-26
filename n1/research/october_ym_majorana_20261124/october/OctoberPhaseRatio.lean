-- SPDX-License-Identifier: Apache-2.0
import OctoberPhaseMoments

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open MeasureTheory Filter OS OS.Ground Extraction.Retain
open scoped Topology BigOperators InnerProductSpace
variable {G : Gauge} {L : Register G} {S : Table L} {V : Chamber S timeAxis}
    (P : Spread V) {R : P.Resolution}

/-- Positive log-convex moments whose even powers detect every smaller
radius determine their outer radius by consecutive ratios. -/
private theorem ratio_edge (Z : ℕ → ℝ) (m : ℝ) (h0 : Z 0 = 1)
    (hz : ∀ n, 0 < Z n) (hc : ∀ n, Z (n+1)^2 ≤ Z n * Z (n+2))
    (hmax : ∀ n, Z (n+1) ≤ m * Z n)
    (he : ∀ t : ℝ, 0 ≤ t → t < m → ∃ n : ℕ, t^(2*n) < Z (2*n)) :
    Tendsto (fun n => Z (n+1) / Z n) atTop (𝓝 m) := by
  let r n := Z (n+1)/Z n
  have hm : Monotone r := monotone_nat_of_le_succ fun n => by
    apply (div_le_div_iff₀ (hz n) (hz (n+1))).mpr
    nlinarith only [hc n]
  apply tendsto_order.2
  constructor
  · intro t ht
    by_cases h : t < 0
    · exact Eventually.of_forall fun n => h.trans (div_pos (hz _) (hz _))
    have hn : ∃ n, t < r n := by
      by_contra! hall
      obtain ⟨k,hk⟩ := he t (le_of_not_gt h) ht
      have hgeom (n : ℕ) : Z n ≤ t^n := by
        induction n with
        | zero => simp [h0]
        | succ n ih =>
          rw [pow_succ']
          exact ((div_le_iff₀ (hz n)).mp (hall n)).trans
            (mul_le_mul_of_nonneg_left ih (le_of_not_gt h))
      exact hk.not_ge (hgeom _)
    obtain ⟨n,hn⟩ := hn
    exact (eventually_ge_atTop n).mono fun k hk => hn.trans_le (hm hk)
  · intro t ht
    exact Eventually.of_forall fun n => ((div_le_iff₀ (hz n)).mpr (hmax n)).trans_lt ht

/-- Compute the maximum modulus of an October compressed observable from
the scalar moments of the unselected ground state. -/
theorem phase_moment_ratio (h : R.Out) (b : P.algebra) (x : R.X) {d : ℝ} (hd : 0 < d)
    (hb : ∀ i, d ≤ ‖R.character i b‖) (hs : ∀ i, ‖R.character i b‖ ≤ ‖R.character x b‖) :
    let Z (n : ℕ) := ∫ i, ‖R.character i b‖^n ∂R.μ
    Tendsto (fun n : ℕ => Z (n+1)/Z n) atTop (𝓝 ‖R.character x b‖) := by
  letI : IsProbabilityMeasure R.μ := h.normalized
  let f (i : R.X) := ‖R.character i b‖
  have hf : Continuous f := (h.weak b).norm
  let Z (n : ℕ) := ∫ i, f i^n ∂R.μ
  have hi (n : ℕ) : Integrable (fun i => f i^n) R.μ :=
    (hf.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz (n : ℕ) : 0 < Z n := by
    apply (pow_pos hd n).trans_le
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (μ:=R.μ) (integrable_const (d^n)) (hi n)
        (fun i => pow_le_pow_left₀ hd.le (hb i) n)
  apply ratio_edge Z (f x) (by simp [Z]) hz
  · intro n
    let t := Z (n+1) / Z n
    have hnon : 0 ≤ ∫ i, f i^(n+2) - (2*t)*f i^(n+1) + t^2*f i^n ∂R.μ :=
      integral_nonneg (fun i => by
        rw [show f i^(n+2) - 2*t*f i^(n+1) + t^2*f i^n = f i^n*(f i-t)^2 by
          simp only [pow_add, pow_one]; ring]
        exact mul_nonneg (pow_nonneg (norm_nonneg _) n) (sq_nonneg _))
    have hj : Integrable (fun i => f i^(n+2) - (2*t)*f i^(n+1)) R.μ :=
      (hi (n+2)).sub ((hi (n+1)).const_mul (2*t))
    rw [integral_add hj ((hi n).const_mul (t^2)),
      integral_sub (hi (n+2)) ((hi (n+1)).const_mul (2*t)), integral_const_mul, integral_const_mul] at hnon
    change 0 ≤ Z (n+2) - 2*t*Z (n+1) + t^2*Z n at hnon
    have ht : t * Z n = Z (n+1) := div_mul_cancel₀ _ (hz n).ne'
    have hstep : 0 ≤ Z (n+2) - t*Z (n+1) := by nlinarith [congrArg (t * ·) ht]
    nlinarith only [mul_nonneg hstep (hz n).le, congrArg (· * Z (n+1)) ht]
  · intro n
    have bound (i : R.X) : f i^(n+1) ≤ f x * f i^n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (hs i) (pow_nonneg (norm_nonneg _) n)
    have hv := integral_mono (hi (n+1)) ((hi n).const_mul (f x)) bound
    simpa only [integral_const_mul] using hv
  · intro t ht hsmall
    by_contra! hall
    have hm : Tall P b t := by
      intro n
      have he (i : R.X) : R.character i ((star b * b)^n) = ((f i^(2*n):ℝ):ℂ) := by
        rw [map_pow,map_mul,map_star,pow_mul,Complex.ofReal_pow]
        congr 1
        change starRingEnd ℂ _ * _ = _
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      rw [← h.ground]
      simp_rw [he,integral_complex_ofReal,Complex.ofReal_re]
      exact hall n
    exact hsmall.not_ge ((all_phase_bounds P h b ht).2 hm x)

end YM.OctoberReview
#print axioms YM.OctoberReview.phase_moment_ratio
