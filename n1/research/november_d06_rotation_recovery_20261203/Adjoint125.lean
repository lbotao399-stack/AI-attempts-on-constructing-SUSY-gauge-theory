import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Finite certificates only, not a formalization of the path integral. -/
namespace D06.Adjoint125

private def mom (k : ℕ) : ℚ := (1-(1/2 : ℚ)^(k+1))/((k:ℚ)+1)

-- Exact radial reproducer for polynomial evaluation at zero using [1/2,1].
private def test (k : ℕ) : ℚ :=
  2473942300578*mom k - 27769364226720*mom (k+1) +
  135268495417440*mom (k+2) - 373501629325440*mom (k+3) +
  639456528110400*mom (k+4) - 695189459188224*mom (k+5) +
  468737952883200*mom (k+6) - 179243548323840*mom (k+7) +
  29767090129920*mom (k+8)

theorem moments (k : Fin 9) : test k = if k = 0 then 1 else 0 := by
  fin_cases k <;> norm_num [test,mom]

-- One-degree quaternion coordinate times the stereographic denominator.
theorem chart_circle_num (z : ℝ) :
    (1-z^2)^2+(2*z)^2=(1+z^2)^2 := by ring

theorem upward_loss (t c d s : ℝ) (ht : 0 ≤ t) (hc : c ≤ 1)
    (hd : 0 ≤ d) (hx : 0 ≤ 1-s) :
    t*c - t * (c*s+d*(1-s)) ≤ t*(1-s) := by
  have h := mul_nonneg (sub_nonneg.mpr hc) hx
  have h' := mul_nonneg hd hx
  exact (show t*c - t*(c*s+d*(1-s)) = t*(c*(1-s)-d*(1-s)) by ring).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) ht)

theorem two_to_minus_hit (q p : ℝ) (hp : q ≤ p) :
    (1-p)+p/2 ≤ 1-q/2 := by linarith

theorem packed_lower_tail (q : ℝ) (hq : q ≤ 1) (J : ℕ) :
    Real.exp ((J:ℝ)*q/4)*(1-q/2)^J ≤ Real.exp (-((J:ℝ)*q/4)) := by
  have hd : 1-q/2 ≤ Real.exp (-q/2) := by linarith [Real.add_one_le_exp (-q/2)]
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1-q/2) hd J
  calc
    _ ≤ Real.exp ((J:ℝ)*q/4)*(Real.exp (-q/2))^J :=
      mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
    _ = Real.exp (-((J:ℝ)*q/4)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem physical_calendar : 24*(1-(7/8:ℝ))=3 ∧
    24*(1-(31/32:ℝ))=3/4 ∧ 24*(1-(63/64:ℝ))=3/8 ∧
    3*(1/4:ℝ)-24*(1-(63/64:ℝ))=3/8 := by norm_num

#print axioms moments
#print axioms chart_circle_num
#print axioms upward_loss
#print axioms two_to_minus_hit
#print axioms packed_lower_tail
#print axioms physical_calendar
end D06.Adjoint125
