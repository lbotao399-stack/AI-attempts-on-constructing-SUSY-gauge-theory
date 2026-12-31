import ChargeLimit.TimeGram
import ChargeLimit.TimePulse

/-! Reflected positivity for smooth positive-side tests suffices.
The proof only needs continuity of the scalar spatial reading
on strictly positive total times. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {a b c e : ℝ} {P H : ℝ → ℝ}
variable {k l : ℝ → ℝ} {η : Fin n → ℝ → ℝ}

theorem pulse_limit (hf : ContinuousOn f (Ioi 0)) (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => cross f (pulse s n) (pulse t n)) atTop (𝓝 (f (s+t))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : ContinuousAt (fun p : ℝ × ℝ => f (p.1+p.2)) (s,t) :=
    (hf.continuousAt (isOpen_Ioi.mem_nhds (add_pos hs ht))).comp
      (f:=fun p : ℝ × ℝ => p.1+p.2) (continuous_fst.add continuous_snd).continuousAt
  have hm : {p : ℝ × ℝ | ‖f (p.1+p.2) - f (s+t)‖ < ε/2} ∈ 𝓝 (s,t) := by
    change ∀ᶠ p in 𝓝 (s,t), ‖f (p.1+p.2) - f (s+t)‖ < ε/2
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hd.eventually (Metric.ball_mem_nhds (f (s+t)) (half_pos hε))
  filter_upwards [pulse_test hs,pulse_test ht,pulse_box hm] with n h₁ h₂ hn
  obtain ⟨hi,he⟩ := pulse_prod s t n
  have hx := entry_integrable hf h₁ h₂
  let w := times (pulse s n) (pulse t n)
  have hu : cross f (pulse s n) (pulse t n) - f (s+t) =
      ∫ p, w p * (f (p.1+p.2)-f (s+t)) ∂(volume.prod volume) := by
    simp_rw [mul_sub]
    rw [integral_sub (show Integrable (fun p => w p * f (p.1+p.2)) _ from hx)
      (hi.mul_const _),integral_mul_const,he,one_mul]
    rfl
  rw [dist_eq_norm,hu]
  refine (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) ?_).trans_lt ?_
  · filter_upwards with p
    have hp : 0 ≤ w p := mul_nonneg ((bump s n).nonneg_normed _) ((bump t n).nonneg_normed _)
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hp]
    by_cases h : p ∈ tsupport (pulse s n) ×ˢ tsupport (pulse t n)
    · exact mul_le_mul_of_nonneg_left (hn h).le hp
    · have hz : w p = 0 := by simpa [entry] using entry_off (fun _ => 1) h
      change w p * _ ≤ w p * _
      rw [hz,zero_mul,zero_mul]
  · rw [integral_mul_const,he,one_mul]
    exact half_lt_self hε

theorem Smeared.hankel (p : Smeared f) (hf : ContinuousOn f (Ioi 0)) : Hankel f := by
  intro n t ht w
  have hi : ∀ᶠ m in atTop, ∀ i, TimeTest (pulse (t i) m) :=
    eventually_all.mpr fun i => pulse_test (ht i)
  have hu := hi.mono fun m h => p.gram hf (η:=fun i => pulse (t i) m) h w
  refine ge_of_tendsto ?_ hu
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (pulse_limit hf (ht i) (ht j))

end ChargeLimit.VacuumSign
