import ChargeLimit.ProbeTail
import ChargeLimit.ProbeRamp

/-! Combine the two bounds before integration, keeping the same denominator as the observable. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

variable (D : Expansion N c)

def raw (β t : ℝ) (u : Mark N) (v : Space N → ℝ) (F : Space N) :=
  (v F + t*u t F)*Real.exp (D.increment β t F)

lemma raw_cont (hu : Joint u) (hv : Continuous v) (β t : ℝ) :
    Continuous (raw D β t u v) :=
  (hv.add (continuous_const.mul (hu.slice t))).mul (Real.continuous_exp.comp (D.inc_cont β t))

lemma tail_nn (hC : 0 < C) (hk : 0 < κ) (hb : 0 < β) (F : Space N) :
    0 ≤ tail D C κ β t u v F := by unfold tail cost; positivity

lemma outer {F : Space N} (hb : 0 < β) (hC : 0 < C) (hk : 0 < κ)
    (hv : v F ^ 2 ≤ C * action 1 F)
    (hd : |D.change t F| ≤ action 1 F / 4 + κ/32 * t^2)
    (hl : Real.exp (-(2*(κ/32 * size β t))) ≤ D.relative β t)
    (ha : κ*t^2 ≤ action 1 F) :
    |raw D β t u v F - v F| * heat β F ≤
      (|t| *D.relative β t) * (tail D C κ β t u v F * heat (β/2) F) := by
  have ha0 := Laplace.nonneg (1:GaugeField N) F
  have h := damped (z:=u t F) (l:=D.l F) (b:=D.b t F) hb hk hC ha0 hv ha
  have hw := outward hb ha0 ha hd hl
  have hp : 0 ≤ heat β F := (Real.exp_pos _).le
  have hn : 0 ≤ tail D C κ β t u v F := tail_nn D hC hk hb F
  apply (mul_le_mul_of_nonneg_right
    (shift β t (D.l F + t*D.b t F) (v F) (u t F) hb) hp).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (abs_nonneg t)) (Real.exp_pos _).le) hp).trans
  apply le_trans _ (le_of_eq (show (|t| * tail D C κ β t u v F) *
    (D.relative β t * heat (β/2) F) = _ by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg t) hn))
  unfold tail Phase.change heat
  exact le_of_eq (by ring)

theorem pointwise {F : Space N} (hb : 0 < β) (ht : t ≠ 0) (he : 0 < ε)
    (hC : 0 < C) (hk : 0 < κ) (hv : v F ^ 2 ≤ C * action 1 F)
    (hd : |D.change t F| ≤ action 1 F / 4 + κ/32 * t^2)
    (hl : Real.exp (-(2*(κ/32 * size β t))) ≤ D.relative β t)
    (hi : action 1 F ≤ 2*(κ*t^2) → |v F + t*u t F| ≤ (ε*|t|)*D.q t F) :
    |raw D β t u v F - removed (κ*t^2) v F| * heat β F ≤
      ((ε*|t|)*(D.q t F * Real.exp (D.increment β t F))) * heat β F +
      (|t| *D.relative β t) * (tail D C κ β t u v F * heat (β/2) F) := by
  have hq := D.sign t F
  have ht' := tail_nn (t:=t) (u:=u) (v:=v) D hC hk hb F
  have hy := (Real.exp_pos _).trans_le hl
  have hp : 0 < heat β F := Real.exp_pos _
  have hp' : 0 < heat (β/2) F := Real.exp_pos _
  have hk' : 0 < κ*t^2 := by positivity
  conv_lhs => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul,removed,sub_mul,mul_assoc (ramp _ _)]
  apply convex (ramp_range _ _) (by positivity) (by positivity)
  · intro h
    rw [raw,abs_mul,abs_of_pos hp,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc (ε*|t|)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hi (ramp_lt hk' h)) (Real.exp_pos _).le) hp.le
  intro h
  rw [← sub_mul,abs_mul,abs_of_pos hp]
  exact outer D hb hC hk hv hd hl (ramp_pos hk' h)

end Insertion

end ChargeLimit.Thermal
