import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace D06ShiftCone148
/-- Both raw AP arcs have at least the new start M*s, under the thermal guard. -/
theorem arc_guards (M d j K : ℕ) (hj : j ≤ 2*d) (hg : 2*M+4*d ≤ K) :
    M+j ≤ K ∧ M ≤ K-(M+j) ∧ M+2*d ≤ K-(M+j) := by omega

/-- The R145 terminal degree still fits with a shifted start; the case d=0 requires M≥1. -/
theorem terminal_guard (M d K : ℕ) (hM : 1 ≤ M) (hs : 16*M ≤ K)
    (hd : 256*d ≤ K) : 2*M+4*(1+34*d) ≤ K := by omega

/-- Real terminal forward factors uniform right up to the tie. -/
theorem real_factor_floor (t c u : ℝ) (h : c^2+u^2=1) :
    u^2/4 ≤ (1-2*c*t+t^2)/4 := by nlinarith [sq_nonneg (t-c)]

/-- Explicit normalization used for the very near-tie weighted lower witness. -/
theorem tiny_clean (C M N h w gap : ℝ) (hp : 0<M) (hn : 0<N)
    (hc : 0≤C) (hh : 0≤h) (hg : 0≤gap) (hw : 1/(N*M) ≤ w)
    (hb : N*h/M ≤ gap) :
    C*(N*h^2) ≤ (C*M^3)*w*gap^2 := by
  have hm : 0 < N*M := mul_pos hn hp
  have hwa : 1 ≤ w*(N*M) := (div_le_iff₀ hm).mp hw
  have g : N*h ≤ gap*M := (div_le_iff₀ hp).mp hb
  have hs := (sq_le_sq₀ (mul_nonneg hn.le hh) (mul_nonneg hg hp.le)).2 g
  have h2 := mul_le_mul_of_nonneg_right hwa (sq_nonneg (gap*M))
  have h3 : N*(N*h^2) ≤ N*(M^3*w*gap^2) := by nlinarith only [hs,h2]
  have h4 := (mul_le_mul_iff_right₀ hn).mp h3
  nlinarith only [mul_le_mul_of_nonneg_left h4 hc]

/-- The logarithms cancel geometrically, with explicit dependence on shift and lower-angle constants. -/
theorem wedge (s M b a x A logN energy : ℝ)
    (hs : 0<s) (hM : 0<M) (hb : 0<b) (ha : 0<a) (hx : 0≤x) (hA : 0≤A)
    (hlog : 0≤logN) (hstart : logN ≤ b*M) (hang : a ≤ s*x)
    (henergy : energy*(M*s)^2 ≤ A*logN^2) :
    energy*a^2 ≤ A*b^2*x^2 := by
  have h1 := (sq_le_sq₀ hlog (mul_nonneg hb.le hM.le)).2 hstart
  have h2 := (sq_le_sq₀ ha.le (mul_nonneg hs.le hx)).2 hang
  have h3 : M^2*(energy*s^2) ≤ M^2*(A*b^2) := by
    nlinarith only [henergy,mul_le_mul_of_nonneg_left h1 hA]
  have h4 := (mul_le_mul_iff_right₀ (sq_pos_of_pos hM)).mp h3
  by_cases he : 0≤energy
  · have hv := mul_le_mul_of_nonneg_left h2 he
    have hz := mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
    nlinarith only [hv,hz]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) (sq_nonneg a)) (by positivity)
#print axioms arc_guards
#print axioms terminal_guard
#print axioms real_factor_floor
#print axioms tiny_clean
#print axioms wedge
end D06ShiftCone148
