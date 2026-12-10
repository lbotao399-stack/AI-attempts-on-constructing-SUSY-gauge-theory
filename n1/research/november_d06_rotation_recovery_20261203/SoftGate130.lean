import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace D06R130SoftGate

theorem gated_variance (g a b : ℝ) :
    g*a^2+(1-g)*b^2-(g*a+(1-g)*b)^2 = g*(1-g)*(a-b)^2 := by ring

theorem gated_score_diff (g a b : ℝ) :
    g*(g*a+(1-g)*b-a)^2 = g*(1-g)^2*(a-b)^2 := by ring

theorem gated_score_diff_price (g a b : ℝ) (hg : 0 ≤ g) (h1g : g ≤ 1) :
    g*(g*a+(1-g)*b-a)^2 ≤ g*(1-g)*(a-b)^2 := by
  rw [gated_score_diff]
  have hg1 : 0 ≤ 1-g := by linarith
  have hg2 : (1-g)^2 ≤ 1-g := by
    have h := mul_nonneg hg hg1
    nlinarith
  calc
    g*(1-g)^2*(a-b)^2 ≤ g*(1-g)*(a-b)^2 :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg2 hg) (sq_nonneg (a-b))

theorem weighted_contrast_price (g a b : ℝ) (hg : 0 ≤ g) (h1g : g ≤ 1) :
    g*(1-g)*(a-b)^2 ≤ 2*g*(1-g)*a^2 + 2*(1-g)*b^2 := by
  have hg1 : 0 ≤ 1-g := by linarith
  have hh : (a-b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a+b)]
  have hgg : 0 ≤ g*(1-g) := mul_nonneg hg hg1
  have hx := mul_le_mul_of_nonneg_left hh hgg
  have hy : g*(1-g) ≤ 1-g := by
    calc
      g*(1-g) ≤ 1*(1-g) := mul_le_mul_of_nonneg_right h1g hg1
      _ = 1-g := by ring
  have hyy := mul_le_mul_of_nonneg_right hy (sq_nonneg b)
  nlinarith

theorem gate_energy_price (e ep p v d M : ℝ)
    (hp : 0 ≤ p)
    (he : e=(1-p)*ep+v-d) (hv0 : 0 ≤ v) (hd0 : 0 ≤ d)
    (hv : v ≤ M) (hd : d ≤ 4*M) (hpe : p*ep ≤ 2*M)
    (he0 : 0 ≤ ep) :
    |e-ep| ≤ 7*M := by
  have hpep : 0 ≤ p*ep := mul_nonneg hp he0
  apply abs_le.mpr
  constructor <;> linarith

theorem two_observation_error (e g ep gp E : ℝ)
    (he : |e-ep| ≤ E) (hg : |g-gp| ≤ E) :
    |(e-g)-(ep-gp)| ≤ 2*E := by
  have h₁ := (abs_le.mp he)
  have h₂ := (abs_le.mp hg)
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩

theorem relative_loss_error (e g ep gp E v : ℝ)
    (hv : 0 < v) (he : v ≤ e) (hep : v ≤ ep)
    (hgp : 0 ≤ gp) (hgpe : gp ≤ ep)
    (hne : |e-ep| ≤ E) (hng : |g-gp| ≤ E) :
    |g/e-gp/ep| ≤ 2*E/v := by
  have he0 : 0 < e := lt_of_lt_of_le hv he
  have hep0 : 0 < ep := lt_of_lt_of_le hv hep
  have hE : 0 ≤ E := le_trans (abs_nonneg _) hne
  have hsplit : g/e-gp/ep = (g-gp)/e + (gp/ep)*(ep-e)/e := by
    field_simp
    ring
  rw [hsplit]
  have h₁ : |(g-gp)/e| ≤ E/e := by
    rw [abs_div, abs_of_pos he0]
    exact div_le_div_of_nonneg_right hng (le_of_lt he0)
  have h₂ : |(gp/ep)*(ep-e)/e| ≤ E/e := by
    rw [abs_div, abs_mul, abs_of_pos he0]
    have hrat0 : 0 ≤ gp/ep := div_nonneg hgp (le_of_lt hep0)
    have hrat1 : gp/ep ≤ 1 := (div_le_one hep0).2 hgpe
    rw [abs_of_nonneg hrat0, abs_sub_comm ep e]
    apply div_le_div_of_nonneg_right _ (le_of_lt he0)
    calc
      gp/ep * |e-ep| ≤ gp/ep * E := mul_le_mul_of_nonneg_left hne hrat0
      _ ≤ 1*E := mul_le_mul_of_nonneg_right hrat1 hE
      _ = E := one_mul E
  calc
    |(g-gp)/e + (gp/ep)*(ep-e)/e| ≤ |(g-gp)/e|+|(gp/ep)*(ep-e)/e| := abs_add_le .. 
    _ ≤ E/e+E/e := add_le_add h₁ h₂
    _ = 2*E/e := by ring
    _ ≤ 2*E/v := div_le_div_of_nonneg_left (by positivity) hv he

theorem square_density_difference (x y : ℝ) :
    |x^2-y^2| ≤ |x-y| * (|x|+|y|) := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_add_le x y) (abs_nonneg _)

theorem two_log_chain (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a/b)+Real.log (b/c) = Real.log (a/c) := by
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb),Real.log_div (ne_of_gt hb) (ne_of_gt hc),
      Real.log_div (ne_of_gt ha) (ne_of_gt hc)]
  ring

theorem rare_exponent : (4:ℚ)*(109845/64000)-4 = 45845/16000 := by norm_num

theorem robust_rate_threshold : (3:ℚ)-45845/16000 = 2155/16000 := by norm_num

theorem eight_moment_price : (3/4:ℚ)*(45845/16000) = 27507/12800 := by norm_num

theorem physical_margin : (2:ℚ) < 45845/16000 := by norm_num

#print axioms gated_variance
#print axioms gated_score_diff
#print axioms gated_score_diff_price
#print axioms weighted_contrast_price
#print axioms gate_energy_price
#print axioms two_observation_error
#print axioms relative_loss_error
#print axioms square_density_difference
#print axioms two_log_chain
#print axioms rare_exponent
#print axioms robust_rate_threshold
#print axioms eight_moment_price
#print axioms physical_margin
end D06R130SoftGate
