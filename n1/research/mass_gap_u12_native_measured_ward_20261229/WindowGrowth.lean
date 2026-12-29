import XuGap.WindowScale

/-!
# Costs absorbed by the fine variation estimate

A controlled cost grows at most exponentially in the rounded root depth.
A rapid error survives multiplication by every such exponential.
-/

noncomputable section
open Filter Topology
namespace XuGap.Measured.Window

def Controlled (θ : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ k : ℝ, ∀ᶠ n in atTop, |f n| ≤ Real.exp (k * rootDepth θ n)

def Rapid (θ : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ k : ℝ, Tendsto (fun n => Real.exp (k * rootDepth θ n) * f n) atTop (𝓝 0)

variable {θ : ℝ} {f g : ℕ → ℝ}

theorem Controlled.mono (hg : Controlled θ g)
    (h : ∀ᶠ n in atTop, |f n| ≤ |g n|) : Controlled θ f := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, (h.and hk).mono fun _ p => p.1.trans p.2⟩

theorem controlled_const (hθ : 0 < θ) (a : ℝ) : Controlled θ (fun _ => a) := by
  refine ⟨1, ?_⟩
  filter_upwards [(root_infty hθ).eventually (eventually_ge_atTop |a|)] with n hn
  rw [one_mul]
  exact (hn.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

theorem Controlled.mul (hf : Controlled θ f) (hg : Controlled θ g) :
    Controlled θ (fun n => f n * g n) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k+l, ?_⟩
  filter_upwards [hk, hl] with n hn hm
  rw [abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul hn hm (abs_nonneg _) (Real.exp_pos _).le

theorem Controlled.add (hf : Controlled θ f) (hg : Controlled θ g) (hθ : 0 < θ) :
    Controlled θ (fun n => f n + g n) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨max k l + 1, ?_⟩
  filter_upwards [hk, hl, (root_infty hθ).eventually (eventually_ge_atTop 1)] with n hn hm h
  have h₁ := hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_left k l) (root_nonneg θ n)))
  have h₂ := hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_right k l) (root_nonneg θ n)))
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [add_mul, one_mul, Real.exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left ((show (2 : ℝ) ≤ rootDepth θ n + 1 by
    change 1 ≤ rootDepth θ n at h
    linarith).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le

theorem Controlled.pow (hf : Controlled θ f) (hθ : 0 < θ) (p : ℕ) :
    Controlled θ (fun n => f n ^ p) := by
  induction p with
  | zero => simpa only [pow_zero] using controlled_const hθ 1
  | succ p ih => simpa only [pow_succ] using ih.mul hf

theorem controlled_nat (hθ : 0 < θ) : Controlled θ (fun n => (n : ℝ)) := by
  have h := (isLittleO_log_rpow_atTop (by positivity : 0 < θ/2)).bound
    (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have h₀ : 0 < (n : ℝ) := by exact_mod_cast hn'
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg h₀.le _)] at hn
  rw [one_mul, abs_of_pos h₀, ← Real.log_le_iff_le_exp h₀]
  exact (le_abs_self _).trans (hn.trans ((root_bounds θ n).1.trans (root_bounds θ n).2.1))

theorem controlled_sea_power {L : ℝ} (hL : 1 < L) (θ p : ℝ) :
    Controlled θ (fun n => (sea θ L n)^p) := by
  refine ⟨-(Real.log L * p), ?_⟩
  filter_upwards with n
  have l := zero_lt_one.trans hL
  rw [sea, ← Real.rpow_mul l.le, abs_of_pos (Real.rpow_pos_of_pos l _),
    Real.rpow_def_of_pos l]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem Rapid.limit (hf : Rapid θ f) : Tendsto f atTop (𝓝 0) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using hf 0

theorem Rapid.add (hf : Rapid θ f) (hg : Rapid θ g) :
    Rapid θ (fun n => f n + g n) := by
  intro k
  simpa only [mul_add, add_zero] using (hf k).add (hg k)

theorem Rapid.mono (hg : Rapid θ g) (h : ∀ᶠ n in atTop, |f n| ≤ |g n|) : Rapid θ f := by
  intro k
  apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp (hg k))
  filter_upwards [h] with n hn
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem Controlled.rapid_mul (hf : Controlled θ f) (hg : Rapid θ g) :
    Rapid θ (fun n => f n * g n) := by
  obtain ⟨l, hl⟩ := hf
  intro k
  apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp (hg (k+l)))
  filter_upwards [hl] with n hn
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), add_mul, Real.exp_add]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
    (abs_nonneg _)

#print axioms XuGap.Measured.Window.Controlled
#print axioms XuGap.Measured.Window.Rapid
#print axioms XuGap.Measured.Window.Controlled.mono
#print axioms XuGap.Measured.Window.controlled_const
#print axioms XuGap.Measured.Window.Controlled.mul
#print axioms XuGap.Measured.Window.Controlled.add
#print axioms XuGap.Measured.Window.Controlled.pow
#print axioms XuGap.Measured.Window.controlled_nat
#print axioms XuGap.Measured.Window.controlled_sea_power
#print axioms XuGap.Measured.Window.Rapid.limit
#print axioms XuGap.Measured.Window.Rapid.add
#print axioms XuGap.Measured.Window.Rapid.mono
#print axioms XuGap.Measured.Window.Controlled.rapid_mul

end XuGap.Measured.Window
