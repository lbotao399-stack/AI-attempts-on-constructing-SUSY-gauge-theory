import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FiniteSharedQScoreNativeCash

/-- The one Cauchy exponent is u/2, not an independent product. -/
theorem joint_alarm (u o a d : ℕ)
    (huo : o≤u) (hua : a≤u) (hd : d≤4*a) :
    4*o+d≤8*u := by omega

theorem alarm_fraction (u o a d : ℝ) (huo : o≤u) (hua : a≤u)
    (hd : d≤4*a) : o/4+d/16≤u/2 := by linarith

theorem centered_ordered_trace {R : Type*} [Ring R] (E Q : R) :
    (E-1)*Q=(E-1)+(E-1)*(Q-1) := by noncomm_ring

theorem centered_whole_cancel (D Z N : ℝ) (hD : D≠0) (hZ : Z≠0) :
    (D*N)/(D*Z)=N/Z := by field_simp

theorem single_q_mark {R : Type*} [CommRing R] (a b : R) (h : a*b=0) :
    (1+a)*(1+b)=1+a+b := by
  rw [show (1+a)*(1+b)=1+a+b+a*b by ring,h,add_zero]

theorem packet_capacity (n : ℕ) (x : ℝ) (hx : 0≤x) :
    1+(n:ℝ)*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have ht := mul_le_mul_of_nonneg_right ih (show 0≤1+x by linarith)
    have hnx : 0≤(n:ℝ)*x*x := mul_nonneg (mul_nonneg (by positivity) hx) hx
    calc
      _ ≤ (1+(n:ℝ)*x)*(1+x) := by nlinarith
      _ ≤ _ := ht

theorem quote_margin (v θ δ : ℝ) (hv : 0<v) (hδ : 0<δ)
    (hθ : θ≤δ/(512*v)) : 4*v*(5*θ)/δ≤5/128 := by
  have h := (le_div_iff₀ (show 0<512*v by positivity)).1 hθ
  apply (div_le_iff₀ hδ).2
  linarith

theorem marked_optional_scale (A θ t : ℝ) (hA : 0≤A)
    (ht : 0≤t) (h : t≤θ/(1+A)) : t*A≤θ := by
  have hh := (le_div_iff₀ (show 0<1+A by linarith)).1 h
  nlinarith

/-- A base amplification gain cannot be extracted for zero base heads. -/
theorem base_extract (R : ℝ) (n : ℕ) (hR : 1≤R) (hn : 1≤n) :
    R≤R^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_one]
  have h : 1≤R^k := one_le_pow₀ hR
  nlinarith

#print axioms joint_alarm
#print axioms alarm_fraction
#print axioms centered_ordered_trace
#print axioms centered_whole_cancel
#print axioms single_q_mark
#print axioms packet_capacity
#print axioms quote_margin
#print axioms marked_optional_scale
#print axioms base_extract
end FiniteSharedQScoreNativeCash
