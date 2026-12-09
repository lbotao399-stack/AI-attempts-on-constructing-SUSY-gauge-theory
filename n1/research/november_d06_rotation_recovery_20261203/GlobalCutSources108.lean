import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite scalar and algebraic budgets for the actual global cut source log.
The original Wilson numerator, holomorphic integration and measure bound are not axiomatized here. -/
namespace D06.GlobalCutSources108

theorem zeroFreeDisc (m eta e : ℝ) (hm : m ≤ 9/8) (_hm0 : 0 ≤ m)
    (he : 1 ≤ e) (he1 : e ≤ 5/4) (_hη : 0 ≤ eta) (hη1 : eta ≤ 1/16) :
    m*(e-1) ≤ 9/32 ∧ m*(e-1)+eta*e ≤ 23/64 ∧ 23/64 < (1/2:ℝ) := by
  have hh := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr he)
  have hh2 := mul_le_mul_of_nonneg_left (show e-1 ≤ 1/4 by linarith) (show (0:ℝ)≤9/8 by norm_num)
  have hhh := mul_le_mul_of_nonneg_right hη1 (show 0≤e by linarith)
  have hhhh := mul_le_mul_of_nonneg_left he1 (show (0:ℝ)≤1/16 by norm_num)
  constructor
  · linarith
  constructor <;> linarith

theorem logarithmBudget (eta e : ℝ) (hη : 0 ≤ eta) (he : e ≤ 5/4) :
    2*eta*e+2*eta ≤ (9/2)*eta := by
  nlinarith [mul_nonneg hη (sub_nonneg.mpr he)]

/-- Difference of powers for arbitrary rings; no commuting assumption. -/
theorem powerDifference {R : Type*} [Ring R] (u v : R) (n : ℕ) :
    u^(n+1)-v^(n+1)=u*(u^n-v^n)+(u-v)*v^n := by
  rw [pow_succ',pow_succ',mul_sub,sub_mul]
  abel

/-- Scalar induction majorant for the norm of a telescoping power difference. -/
theorem powerBudget (r D : ℝ) (n : ℕ) (hr : 0 ≤ r) (_hD : 0 ≤ D)
    (d : ℕ → ℝ) (h0 : d 1 ≤ D)
    (hstep : ∀ k, d (k+2) ≤ r*d (k+1)+r^(k+1)*D) :
    d (n+1) ≤ (n+1:ℕ)*r^n*D := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hr
    calc
      d (n+1+1) ≤ r*d (n+1)+r^(n+1)*D := by simpa [Nat.add_assoc] using hstep n
      _ ≤ r*((n+1:ℕ)*r^n*D)+r^(n+1)*D := by linarith
      _ = _ := by push_cast; rw [pow_succ]; ring

#print axioms zeroFreeDisc
#print axioms logarithmBudget
#print axioms powerDifference
#print axioms powerBudget
end D06.GlobalCutSources108
