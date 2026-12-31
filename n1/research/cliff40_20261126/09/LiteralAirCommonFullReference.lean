import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LiteralAirCommonFullReference
open scoped BigOperators

theorem common_exponent {R : Type*} [CommRing R]
    (A A0 Ac D Dc j jc c cc z : R) :
    -(A-A0) -(A0-Ac)-D+j+c+z =
      -Dc+jc+cc+ (-(A-Ac+D-Dc)+(j-jc)+(c-cc)+z) := by ring

theorem bilinear_diff {R : Type*} [CommRing R] (a b C aT bT : R) :
    a*C*aT-b*C*bT = (a-b)*C*aT+b*C*(aT-bT) := by
  ring

theorem common_average {R X : Type*} [CommRing R]
    (S : Finset X) (f : X→R) (c : R) :
    (∑ i ∈ S, c*f i)=c*(∑ i ∈ S,f i) := by rw [Finset.mul_sum]

theorem cold_owner_squarezero {R : Type*} [CommRing R] (a b : R)
    (h : a*b=0) : (1+a)*(1+b)=1+a+b := by
  rw [show (1+a)*(1+b)=1+a+b+a*b by ring,h,add_zero]

theorem two_local_perturbations {R : Type*} [CommRing R] (A A0 Aref : R) :
    A-Aref=(A-A0)+(A0-Aref) := by ring

theorem cold_field_price (p : ℝ) (n : ℕ) (hp : 0≤p) :
    (∑ i ∈ Finset.range (n+1), p^i) ≤ (1+p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : p^(n+1) ≤ (1+p)^n*p := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (by linarith) n) hp
    calc
      _ ≤ (1+p)^n+(1+p)^n*p := add_le_add ih hpow
      _ = _ := by ring

#print axioms common_exponent
#print axioms bilinear_diff
#print axioms common_average
#print axioms cold_owner_squarezero
#print axioms two_local_perturbations
#print axioms cold_field_price
end LiteralAirCommonFullReference
