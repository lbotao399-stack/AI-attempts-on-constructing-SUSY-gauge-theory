import ExactContacts.SecondBound

/-!
# Exact response of the centered first moment on the undivided law
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ}

theorem exp_step (x : ℝ) : |Real.exp x-1| ≤ |x| * (Real.exp x+1) := by
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at a
  have b := mul_le_mul_of_nonneg_right (le_abs_self x) (Real.exp_pos x).le
  have d := mul_nonneg (abs_nonneg x) (Real.exp_pos x).le
  exact abs_le.mpr ⟨by linarith only [Real.add_one_le_exp x,neg_le_abs x,d],
    by linarith only [a,b,abs_nonneg x]⟩

def response (β t : ℝ) (U : Config n) :=
  l.deviation β U * (Real.exp (-t*l.deviation β U)-1)

theorem response_cont (β t : ℝ) : Continuous (l.response β t) :=
  (l.deviation_cont β).mul ((continuous_const.mul (l.deviation_cont β)).rexp.sub continuous_const)

theorem response_le (β t : ℝ) (U : Config n) :
    |l.response β t U| ≤ |t| * (l.second β t U+l.deviation β U^2) := by
  rw [response,abs_mul]
  refine (mul_le_mul_of_nonneg_left (exp_step _) (abs_nonneg _)).trans_eq ?_
  rw [abs_mul,abs_neg,second]
  calc
    _ = |t| * (|l.deviation β U|^2*Real.exp (-t*l.deviation β U)+|l.deviation β U|^2) := by ring
    _ = _ := by rw [sq_abs]

def factor (β t : ℝ) := Real.exp (t*(l.average β-6*(n:ℝ)^4))

theorem impulse (β t : ℝ) (U : Config n) :
    l.response β t U * l.W β U =
      l.factor β t * (l.deviation β U * l.W (β+t) U) - l.deviation β U * l.W β U := by
  have e : Real.exp (-t*l.deviation β U)*l.W β U = l.factor β t * l.W (β+t) U := by
    rw [factor,deviation,show -t * (deficit P U - l.average β) =
      t*l.average β + -t*deficit P U by ring,Real.exp_add,mul_assoc,l.coupled,
      ←mul_assoc,←Real.exp_add]
    ring_nf
  rw [response,mul_sub,mul_one,sub_mul,mul_assoc _ (Real.exp _),e]
  ring

end TiltLaw

end ExactContacts.Curvature
