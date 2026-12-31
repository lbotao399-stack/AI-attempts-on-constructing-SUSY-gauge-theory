import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GeneratedSharedPositiveOwnerCash
open scoped BigOperators

theorem ideal_body {R S : Type*} [Ring R] [Ring S] (b : R →+* S)
    (I K : R) (h : b I=1) : b (K*I)=b K := by rw [map_mul,h,mul_one]

theorem owner_split {R : Type*} [CommRing R] (w g : R) :
    w=g*w+(1-g)*w := by ring

theorem three_union (u o a d s : ℕ)
    (ho : o≤u) (ha : a≤u) (hd : d≤u) (hs : s≤4*a) :
    4*o+s+4*d≤12*u := by omega

theorem three_alarm_fraction (u o a d s : ℝ)
    (ho : o≤u) (ha : a≤u) (hd : d≤u) (hs : s≤4*a) :
    o/6+s/24+d/6≤u/2 := by linarith

theorem compact_degree_price (p : ℝ) (n : ℕ) (hp : 0≤p) :
    (∑ i ∈ Finset.range (n+1), p^i) ≤ (1+p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have hpow : p^(n+1) ≤ (1+p)^n*p := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (by linarith) n) hp
    calc
      _ ≤ (1+p)^n+(1+p)^n*p := add_le_add ih hpow
      _ = _ := by ring

theorem marked_owner_fee (K : ℝ) (n : ℕ) (hK : 0≤K) :
    K*(1+K)^n ≤ (1+K)^(n+1) := by
  rw [pow_succ]
  rw [mul_comm K]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) n)

theorem decorated_root_factor (P D q : ℝ) :
    P+P*D*q=P*(1+D*q) := by ring

theorem gross_tail_not_small (B : ℝ) (hB : 1≤B) :
    1≤Real.exp (-B)*Real.exp (B^2) := by
  rw [←Real.exp_add]
  exact Real.one_le_exp (by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0≤B by linarith)])

#print axioms ideal_body
#print axioms owner_split
#print axioms three_union
#print axioms three_alarm_fraction
#print axioms compact_degree_price
#print axioms marked_owner_fee
#print axioms decorated_root_factor
#print axioms gross_tail_not_small
end GeneratedSharedPositiveOwnerCash
