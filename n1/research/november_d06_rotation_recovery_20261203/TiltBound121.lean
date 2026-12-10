import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-! Finite exact checks. PW decomposition, Wilson spectral limits and the
thermal trace are mathematical inputs checked in the accompanying review. -/
namespace D06TiltBound121

/-- Integer-spin SU(2) Laurent weight sum, with x=e^(2 i θ) and y=x⁻¹. -/
def chars {R : Type*} [CommRing R] (x y : R) : ℕ → R
  | 0 => 1
  | h+1 => chars x y h + x^(h+1) + y^(h+1)

theorem char_difference {R : Type*} [CommRing R] (x y : R) (h : ℕ) :
    chars x y (h+1) - chars x y h = x^(h+1) + y^(h+1) := by
  rw [chars]; ring

theorem pair_square {R : Type*} [CommRing R] (x y : R) (hxy : x*y=1) (h : ℕ) :
    (x^h+y^h)^2 = 2+x^(2*h)+y^(2*h) := by
  have hs : x^h*y^h = 1 := by rw [← mul_pow, hxy, one_pow]
  rw [two_mul h, pow_add, pow_add]
  linear_combination 2*hs

/-- A high-box projection does not cost the low coherent component. -/
theorem high_block {R : Type*} [Ring R] (B E ξ : R)
    (h : B*E=0) (k : B*(ξ*E)=ξ*E) :
    B*((1+ξ)*E)=ξ*E := by
  rw [add_mul, one_mul, mul_add, h, k, zero_add]

/-- Algebraic compression in a noncommutative ring; self-adjoint ξ then
has the stated exact squared norm on the entire low projected space. -/
theorem square_block {R : Type*} [Ring R] (E ξ δ : R)
    (he : E*E=E) (hx : ξ^2=2+δ) (hd : E*δ*E=0) :
    E*ξ^2*E=E+E := by
  rw [hx, mul_add, add_mul, hd, add_zero]
  calc E*2*E = E*E+E*E := by noncomm_ring
       _ = E+E := by rw [he]

theorem box_disjoint (r e b h : ℝ) (hr : 4*e<r)
    (hb : 0<b) (hb' : 4<r*b) (hh : r*b-1≤h) :
    e*b<h-1-e*b ∧ 2*e*b<2*h-1 := by
  have ht := mul_lt_mul_of_pos_right hr hb
  constructor <;> nlinarith

theorem lower_cosh_cert :
    (13:ℝ)^2*(1-(88/100:ℝ)^2)^3 < (3-2*(88/100:ℝ)^2)^2 := by norm_num

theorem upper_root_cert :
    (34/100:ℝ)^2 < 1-(94/100:ℝ)^2 := by norm_num

theorem upper_moment_cert :
    2*(3-2*(94/100:ℝ)^2)/((1-(94/100:ℝ)^2)*(34/100))+
      (94/100)/(1-(94/100:ℝ)^2)<200 := by norm_num

theorem second_moment_cert :
    2*(200:ℝ)/(6/100:ℝ)^2 < 120000 := by norm_num

theorem symbol_certificate (G G0 L L2 : ℝ) (hL : 13 < L) (hL2 : L2 ≤ 120000)
    (hg : L*(2/1000:ℝ)^2/6-L2*(2/1000:ℝ)^4/120 ≤ G)
    (hg0 : G0 ≤ (2/1000:ℝ)^2/2) :
    76/10*(1/1000:ℝ)^2 < G-G0/2 := by linarith

theorem comparison :
    (4:ℝ)*(67/10)*(1/1000)^2 < 4*(76/10)*(1/1000)^2 := by norm_num

theorem retained :
    ((27/100:ℝ)*4+39/10)/1000 < 60/100 := by norm_num

#print axioms char_difference
#print axioms pair_square
#print axioms high_block
#print axioms square_block
#print axioms box_disjoint
#print axioms lower_cosh_cert
#print axioms upper_root_cert
#print axioms upper_moment_cert
#print axioms second_moment_cert
#print axioms symbol_certificate
#print axioms comparison
#print axioms retained
end D06TiltBound121
