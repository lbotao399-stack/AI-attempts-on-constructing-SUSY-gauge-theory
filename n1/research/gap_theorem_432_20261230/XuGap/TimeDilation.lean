import XuGap.SchwartzBlock

/-!
# Xu C.1. Time dilation in the block seminorm

The frequency scale K acts on time by K h(K t). Its mass is
unchanged. Use the seminorm already used for the unit intervals.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

abbrev TimeTest := 𝓢(ℝ, ℂ)

def timeDilate (f : TimeTest) (K : ℝ) : TimeTest :=
  if h : K = 0 then 0 else K • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ ℝ K h).toContinuousLinearEquiv f

theorem timeDilate_apply (f : TimeTest) {K : ℝ} (hk : 0 < K) (t : ℝ) :
    timeDilate f K t = K • f (K * t) := by
  rw [timeDilate, dif_neg hk.ne']
  rfl

theorem timeDilate_norm (f : TimeTest) {K : ℝ} (hk : 0 < K) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (timeDilate f K) t‖ =
      K^(n+1) * ‖iteratedDeriv n f (K*t)‖ := by
  have he : ⇑(timeDilate f K) = K • (fun t => f (K*t)) :=
    funext (timeDilate_apply f hk)
  have hd : ContDiff ℝ n (fun t : ℝ => f (K*t)) :=
    (f.smooth n).comp (contDiff_const.mul contDiff_id)
  rw [he, iteratedDeriv_const_smul hd.contDiffAt,
    iteratedDeriv_comp_const_smul (f.smooth n), norm_smul, norm_smul,
    Real.norm_of_nonneg hk.le, Real.norm_of_nonneg (pow_nonneg hk.le n)]
  ring

theorem timeDilate_seminorm (f : TimeTest) {K : ℝ} (hk : 1 ≤ K) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (timeDilate f K) ≤
       K^(n+1) * SchwartzMap.seminorm ℂ k n f := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have hf := apply_nonneg (SchwartzMap.seminorm ℂ k n) f
  apply SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity)
  intro t
  rw [timeDilate_norm f hp, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (SchwartzMap.le_seminorm' ℂ k n f (K*t)))
    (by positivity)
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (le_mul_of_one_le_left (abs_nonneg _) hk) _) (norm_nonneg _)

theorem time_derivative (f : TimeTest) (n : ℕ) :
    ⇑(((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ))^n) f) = iteratedDeriv n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, iteratedDeriv_succ, ← ih]
    rfl

theorem time_derivative_seminorm (f : TimeTest) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k 0 (((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ))^n) f) ≤
      SchwartzMap.seminorm ℂ k n f := by
  refine SchwartzMap.seminorm_le_bound' ℂ _ _ _ (apply_nonneg _ _) (fun x => ?_)
  rw [time_derivative, iteratedDeriv_zero]
  exact SchwartzMap.le_seminorm' ℂ k n f x

def timeCost (f : TimeTest) (n : ℕ) : ℝ :=
  smearTest volume f + (SchwartzMap.seminorm ℂ 0 n f +
    SchwartzMap.seminorm ℂ (volume : Measure ℝ).integrablePower n f)

theorem timeCost_nonneg (f : TimeTest) (n : ℕ) : 0 ≤ timeCost f n :=
  add_nonneg (apply_nonneg _ _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

theorem block_timeCost (f : TimeTest) (n : ℕ) :
    blockTest volume (1 : ℝ) n f ≤ timeCost f n := by
  change smearTest volume f + _ ≤ smearTest volume f + _
  exact add_le_add le_rfl (add_le_add (time_derivative_seminorm f 0 n)
    (time_derivative_seminorm f _ n))

theorem timeDilate_cost (f : TimeTest) {K : ℝ} (hk : 1 ≤ K) (n : ℕ) :
    blockTest volume (1 : ℝ) n (timeDilate f K) ≤ K^(n+1) * timeCost f n := by
  refine (block_timeCost _ _).trans ?_
  unfold timeCost smearTest
  simp only [_root_.add_apply, mul_add]
  have aux (k i : ℕ) (hi : i ≤ n) :
      SchwartzMap.seminorm ℂ k i (timeDilate f K) ≤
      K^(n+1) * SchwartzMap.seminorm ℂ k i f :=
    (timeDilate_seminorm f hk k i).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (Nat.add_le_add_right hi 1))
        (apply_nonneg _ _))
  exact add_le_add (add_le_add (aux _ 0 (Nat.zero_le _)) (aux _ 0 (Nat.zero_le _)))
    (add_le_add (aux _ n le_rfl) (aux _ n le_rfl))

end XuGap
