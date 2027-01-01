import XuGap.TimeDilation

/-!
# Compact time windows at fixed spacelike margin

Only the fixed window is differentiated in the product rule in
addition to the dilated kernel. Its derivative cost is independent
of K and of both external energies.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def compactTime {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    TimeTest where
  toFun := f
  smooth' := hs
  decay' k n := by
    have h : HasCompactSupport (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    have hi : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow k).mul (hs.continuous_iteratedFDeriv hi).norm)
    exact ⟨C,fun x => (le_trans (le_abs_self _) (hC x))⟩

variable (b : ContDiffBump (0 : ℝ)) (f : TimeTest)

def timeWindow : TimeTest :=
  compactTime (f := fun t => (b t : ℂ))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤)))
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp))

def timeLocal : TimeTest :=
  compactTime (f := fun t => (b t : ℂ) * f t)
    ((timeWindow b).smooth' |>.mul f.smooth')
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp) |>.mul_right)

theorem timeLocal_apply (t : ℝ) : timeLocal b f t = (b t : ℂ) * f t := rfl

theorem timeLocal_support {t : ℝ} (ht : b.rOut ≤ |t|) :
    timeLocal b f t = 0 := by
  rw [timeLocal_apply,b.zero_of_le_dist (by simpa using ht)]
  simp

theorem timeLocal_inside {t : ℝ} (ht : |t| < b.rIn) (n : ℕ) :
    iteratedDeriv n (⇑(f - timeLocal b f)) t = 0 := by
  have he : ⇑(f - timeLocal b f) =ᶠ[𝓝 t] ⇑(0 : TimeTest) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with x hx
    have h : b x = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact le_of_lt hx)
    simp [timeLocal_apply,h]
  rw [he.iteratedDeriv_eq n, ← time_derivative]
  simp

theorem timeDilate_weight {K : ℝ} (hk : 1 ≤ K) (k n : ℕ) :
    K^k * SchwartzMap.seminorm ℂ k n (timeDilate f K) ≤
       K^(n+1) * SchwartzMap.seminorm ℂ k n f := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have hf := apply_nonneg (SchwartzMap.seminorm ℂ k n) f
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < K^k)]
  apply SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity)
  intro t
  rw [timeDilate_norm f hp, le_div_iff₀ (by positivity : 0 < K^k)]
  have h := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm' ℂ k n f (K*t))
    (pow_nonneg hp.le (n+1))
  rw [abs_mul,abs_of_pos hp,mul_pow] at h
  exact le_trans (le_of_eq (by ring)) h

def timeLocalCost (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
    SchwartzMap.seminorm ℂ 0 i (timeWindow b) * SchwartzMap.seminorm ℂ k (n-i) f

theorem timeLocalCost_nonneg (k n : ℕ) : 0 ≤ timeLocalCost b f k n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (apply_nonneg _ _)

theorem timeLocal_weight {K : ℝ} (hk : 1 ≤ K) (k n : ℕ) :
    K^k * SchwartzMap.seminorm ℂ k n (timeLocal b (timeDilate f K)) ≤
      K^(n+1) * timeLocalCost b f k n := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have hc := timeLocalCost_nonneg b f k n
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < K^k)]
  apply SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity)
  intro t
  have hi : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
  have h := norm_iteratedFDeriv_mul_le ((timeWindow b).smooth ⊤) ((timeDilate f K).smooth ⊤) t hi
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg t) k)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < K^k), timeLocalCost,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hf := apply_nonneg (SchwartzMap.seminorm ℂ k (n-i)) f
  have h₁ := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (timeWindow b) i t
  have h₂ := (mul_le_mul_of_nonneg_left
    (SchwartzMap.le_seminorm ℂ k (n-i) (timeDilate f K) t)
    (pow_nonneg hp.le k)).trans ((timeDilate_weight f hk k (n-i)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk
        (Nat.add_le_add_right (Nat.sub_le n i) 1)) hf))
  refine le_trans (le_of_eq ?_) ((mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (n.choose i))) h₂
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))).trans_eq ?_)
  · ring
  · ring

end XuGap
