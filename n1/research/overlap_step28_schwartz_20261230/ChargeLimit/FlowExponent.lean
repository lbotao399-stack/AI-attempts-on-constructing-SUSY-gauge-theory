import ChargeLimit.FlowCut

/-! Fourier, metric and time conventions. The margin to the
light cone controls the decay uniformly in spatial momentum. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

open Tubes Physical

def rate (z : Four) := vectorIm z 3 - ‖spacePart (vectorIm z)‖

lemma rate_pos (hz : z ∈ future) : 0 < rate z := sub_pos.mpr (strictFuture.gap hz)

lemma rate_continuous : Continuous rate := by unfold rate spacePart vectorIm; fun_prop

lemma paired_margin (hp : cone p) (v : X) :
    (v 3 - ‖spacePart v‖) * p 3 ≤ lorentzForm p v := by
  let q := WithLp.toLp 2 p
  have hq : weakFuture q := hp
  have he : lorentzForm p v = v 3 * p 3 - ⟪spacePart v,spacePart q⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [lorentzForm,metric,spacePart,q,Fin.sum_univ_four,Fin.sum_univ_three]
    ring
  rw [he,sub_mul]
  exact sub_le_sub_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hq.bound (norm_nonneg _))) _

def oscillation (z : Four) (ξ : X) : ℂ :=
  I * ∑ i, ((2 * Real.pi * ξ i : ℝ) : ℂ) * z i

lemma oscillation_freq (z : Four) (p : Fin 4 → ℝ) :
    oscillation z (freq p) = I * ∑ i, ((metric i * p i : ℝ) : ℂ) * z i := by
  apply congrArg (I * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((2 * Real.pi * (metric i * p i / (2 * Real.pi)) : ℝ) : ℂ) * z i = _
  rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]

lemma oscillation_add (z w : Four) (ξ : X) :
    oscillation (z+w) ξ = oscillation z ξ + oscillation w ξ := by
  simp [oscillation,mul_add,Finset.sum_add_distrib]

lemma oscillation_smul (c : ℂ) (z : Four) (ξ : X) :
    oscillation (c • z) ξ = c * oscillation z ξ := by
  simp only [oscillation,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm c]
  apply congrArg (I * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma oscillation_smooth (z : Four) : ContDiff ℝ ∞ (oscillation z) := by
  unfold oscillation
  refine contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.mul ?_ contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun ξ : X =>
    2 * Real.pi * ξ i) by fun_prop)

lemma oscillation_re (z : Four) (p : Fin 4 → ℝ) :
    (oscillation z (freq p)).re = -lorentzForm p (vectorIm z) := by
  rw [oscillation_freq,I_mul_re,Complex.im_sum]
  simp [lorentzForm,vectorIm]

lemma oscillation_bound (hp : cone p) (z : Four) :
    ‖oscillation z (freq p)‖ ≤ 4 * p 3 * ‖z‖ := by
  rw [oscillation_freq,norm_mul,norm_I,one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g:=fun _ => p 3 * ‖z‖) fun i _ => ?_).trans_eq ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      show |metric i| = 1 by simp [metric]; split <;> simp,one_mul]
    exact mul_le_mul (hp.component i) (norm_le_pi_norm z i) (norm_nonneg _) hp.1
  simp [mul_assoc]

lemma oscillation_coord (x : X) (p : Fin 4 → ℝ) :
    oscillation (coord x) (freq p) = I * (lorentzForm p x : ℂ) := by
  simp [oscillation_freq,lorentzForm,coord]

lemma oscillation_tick (t : ℝ) (p : Fin 4 → ℝ) :
    oscillation (tick t) (freq p) = -(t * p 3 : ℝ) := by
  simp [oscillation_freq,tick,atTime,metric,Fin.sum_univ_four]
  ring_nf
  simp

def heatSymbol (z : Four) (ξ : X) := exp (oscillation z ξ)

lemma heatSymbol_bound {r : ℝ} (hp : cone p) (hd : r ≤ rate z) :
    ‖heatSymbol z (freq p)‖ ≤ Real.exp (-r * p 3) := by
  rw [heatSymbol,norm_exp,oscillation_re,neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg
    ((mul_le_mul_of_nonneg_right hd hp.1).trans (paired_margin hp _)))

end ChargeLimit.Heat
