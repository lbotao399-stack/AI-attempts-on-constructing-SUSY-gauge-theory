import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace D06MaskWick155

theorem radialIdentity (l c : ℝ) :
    l*(1-c) = (l*(1-c^2) + l*(1-c)^2)/2 := by ring

theorem sylvesterEntry (l m b : ℝ) (h : 0 < l+m) :
    l*(b/(l+m))+(b/(l+m))*m = b := by
  field_simp

theorem rateCoefficient (l m b : ℝ) (hl : 0 < l) (hm : 0 ≤ m) :
    |l*(b/(l+m))| ≤ |b| := by
  rw [abs_mul, abs_of_pos hl, abs_div, abs_of_pos (by positivity : 0 < l+m)]
  have hz := mul_nonneg (abs_nonneg b) hm
  have eq : l * (|b| / (l+m)) = (|b| * l)/(l+m) := by ring
  rw [eq]
  apply (div_le_iff₀ (by positivity : 0 < l+m)).mpr
  nlinarith

theorem symmetricTracePair {I : Type*} [Fintype I] (l : I → ℝ)
    (u d : I → I → ℝ) (hu : ∀ i j, u i j = u j i) (hd : ∀ i j, d i j = d j i) :
    (∑ i, ∑ j, (l i+l j)*u i j*d i j) = 2*(∑ i, ∑ j, l i*u i j*d i j) := by
  have eq (i j : I) : (l i+l j)*u i j*d i j = l i*u i j*d i j + l j*u i j*d i j := by ring
  simp_rw [eq, Finset.sum_add_distrib]
  have hsum : (∑ i, ∑ j, l j*u i j*d i j) = (∑ i, ∑ j, l i*u i j*d i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hu j i, hd j i]
  rw [hsum]
  ring

theorem centeredDrift (l m x d dmean : ℝ) (hm : m = -dmean) :
    l*(x+m+d)=l*(x+(d-dmean)) := by rw [hm]; ring

theorem quadraticProductRule (l m x y r s gamma : ℝ) :
    (l*(x+r))*y+x*(m*(y+s))-2*gamma
      = (l+m)*x*y+l*r*y+m*x*s-2*gamma := by ring

theorem denseBandPowers : (-(2:ℚ)+8/5+11/5-7/4=1/20) ∧
    (-(2:ℚ)+8/5+4*(1+1/5-11/10)=0) := by norm_num

theorem orthogonalSpectralDebit {I : Type*} [Fintype I] (v x : I → ℝ) (d : ℝ)
    (h : ∀ i, x i ≤ 1) :
    d * (∑ i, if x i ≤ 1-d then v i^2 else 0) ≤ ∑ i, (1-x i)*v i^2 := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with ht
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · simpa using mul_nonneg (sub_nonneg.mpr (h i)) (sq_nonneg (v i))

#print axioms radialIdentity
#print axioms sylvesterEntry
#print axioms rateCoefficient
#print axioms symmetricTracePair
#print axioms centeredDrift
#print axioms quadraticProductRule
#print axioms denseBandPowers
#print axioms orthogonalSpectralDebit

end D06MaskWick155
