import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
namespace ColdAugmentedHistoryPin

theorem three_square (a b c : ℝ) :
    (a+b+c)^2≤3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]

theorem warm_absorb (u e q E : ℝ) (hu : 0≤u)
    (h : u≤3*e+3*q+(3/16:ℝ)*u+2*E) :
    u≤6*e+6*q+4*E := by linarith

theorem cold_square (a b : ℝ) : (a+b)^2≤2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem joint_sum (u v e q c E L : ℝ)
    (hu : 0≤u) (he : 0≤e) (hL : 3≤L)
    (h1 : u≤6*e+6*L*q+2*L*c+4*E)
    (h2 : L*v≤2*(u+e)) :
    u+v≤13*e+12*L*q+4*L*c+8*E := by
  have hv : v≤u+e := by
    by_contra! hn
    have hp := mul_pos (show 0<L by linarith) (sub_pos.mpr hn)
    have hz := mul_nonneg (show 0≤L-2 by linarith) (add_nonneg hu he)
    nlinarith
  linarith

theorem uniform_signed_energy (u v E m C : ℝ)
    (hu : 0≤u) (hv : 0≤v) (hC : 0<C)
    (hE : u+v≤C*E) (hm : -(1/(2*C))≤m) :
    (1/(2*C))*(u+v)≤m*u+E := by
  have hh : (u+v)/C≤E := (div_le_iff₀ hC).2 (by simpa [mul_comm] using hE)
  have hm1 := mul_le_mul_of_nonneg_right hm hu
  have hv1 := mul_nonneg (show 0≤1/(2*C) by positivity) hv
  have heq : (u+v)/C = 2*((1/(2*C))*(u+v)) := by field_simp
  rw [heq] at hh
  nlinarith

theorem markov_threshold (d : ℝ) (hd : 1/4<d) : 1≤16*d^2 := by
  nlinarith [sq_nonneg (d-1/4)]

theorem compensation {R : Type*} [Ring R] (x : R) (hx : x*x=0) :
    (1-x)*(1+x)=1 := by
  noncomm_ring [hx]
#print axioms three_square
#print axioms warm_absorb
#print axioms cold_square
#print axioms joint_sum
#print axioms uniform_signed_energy
#print axioms markov_threshold
#print axioms compensation
end ColdAugmentedHistoryPin
