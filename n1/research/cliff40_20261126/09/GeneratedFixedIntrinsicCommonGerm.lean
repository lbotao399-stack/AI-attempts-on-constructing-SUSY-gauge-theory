import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GeneratedFixedIntrinsicCommonGerm

theorem fixed_margin (r a b : ℝ) (hr : 0≤r)
    (ha : |a|≤r/8) (hb : |b|≤r/4) : |a+b|≤r/2 := by
  have h := abs_add_le a b
  linarith

theorem translated_face (r a b : ℝ)
    (ha : r/2≤|a|) (hb : |b|≤r/4) :
    r/4≤|a-b| := by
  have h := abs_add_le (a-b) b
  rw [show a-b+b=a by ring] at h
  linarith

theorem quadratic_young (p q a b : ℝ) (hp : 0<p) :
    p*(a^2-b^2)-2*q*a*b ≥ p*a^2/2-(p+2*q^2/p)*b^2 := by
  have hs : 0≤(p*a-2*q*b)^2 := sq_nonneg _
  apply (le_of_sub_nonneg)
  have hh : 0≤(p*a-2*q*b)^2/(2*p) := div_nonneg hs (by positivity)
  calc
    0 ≤ (p*a-2*q*b)^2/(2*p) := hh
    _ = _ := by field_simp; ring

theorem side_margin (c C r d : ℝ) (h : C*d^2≤c*r^2/2) :
    c*r^2-C*d^2≥c*r^2/2 := by linarith

theorem normalized_addition (z e bz be : ℝ) (hz : z≠0)
    (hbz : bz≠0) (hb : bz+be≠0) :
    (z+e)/(bz+be)=(z/bz)*((1+e/z)/(1+be/bz)) := by
  have h1 : 1+be/bz≠0 := by
    intro h
    apply hb
    have hh := (div_eq_iff hbz).mp (show be/bz = -1 by linarith)
    linarith
  field_simp

theorem exact_product_split {R : Type*} [CommRing R] (a b c d : R) :
    (1+a)*(1+b)-(1+c)*(1+d)
       =(a-c)*(1+d)+(b-d)*(1+c)+(a-c)*(b-d) := by ring

theorem marked_log_telescoping (u v a b : ℝ) (hu : u≠0) (hv : v≠0) :
    b/v-a/u=(b-a)/v+a*(u-v)/(u*v) := by
  field_simp
  ring

theorem exponent_order :
    (1/1000:ℚ)<3/1000 ∧ (3/1000:ℚ)<1/200 ∧
    (-131/100:ℚ)+2*(1/1000:ℚ)< -11/10 := by norm_num

#print axioms fixed_margin
#print axioms translated_face
#print axioms quadratic_young
#print axioms side_margin
#print axioms normalized_addition
#print axioms exact_product_split
#print axioms marked_log_telescoping
#print axioms exponent_order
end GeneratedFixedIntrinsicCommonGerm
