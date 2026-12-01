import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace NovemberTiedMajoranaKernelBridge

theorem outside_cell (J h : ℕ) (hJ : 4≤J) (hh : 0<h) : h<J*h := by
  nlinarith

theorem roll_filter_strict (a : ℝ) (ha : 0<a) (hb : a<1) :
    a^2<a := by
  nlinarith [mul_pos ha (sub_pos.mpr hb)]

theorem incompatible_penalty_mean (L w : ℝ) (hL : 1<L)
    (hp : w^2=L) (hm : w=L) : False := by
  rw [hm] at hp
  nlinarith [mul_pos (show 0<L by linarith) (sub_pos.mpr hL)]

theorem near_one_gap (L w e : ℝ) (hw : 0<w) (he : 0≤e)
    (h : w≤1+e) (hL : (1+e)^2<L) : 0<L-w^2 := by
  have h2 := pow_le_pow_left₀ hw.le h 2
  linarith

theorem crosswalk_floor (u q E A B b C : ℝ)
    (hu : 0≤u) (hb : 0<b) (hC : 0<C)
    (h1 : u≤A*q+B*E) (hq : 0≤A*q+B*E)
    (hA : 2*A^2≤C*b) (hB : 4*B^2≤C) :
    u^2≤ C*(b*q^2+E^2/2) := by
  have hsq := pow_le_pow_left₀ hu h1 2
  nlinarith only [hsq,sq_nonneg (A*q-B*E),
    mul_le_mul_of_nonneg_right hA (sq_nonneg q),
    mul_le_mul_of_nonneg_right hB (sq_nonneg E)]

#print axioms outside_cell
#print axioms roll_filter_strict
#print axioms incompatible_penalty_mean
#print axioms near_one_gap
#print axioms crosswalk_floor
end NovemberTiedMajoranaKernelBridge
