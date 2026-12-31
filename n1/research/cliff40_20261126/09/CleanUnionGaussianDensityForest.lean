import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CleanUnionGaussianDensityForest

theorem cut_normalization {K : Type*} [Field K] (z a b : K)
    (hz : z ≠ 0) (ha : a ≠ 0) :
    (a/z)*(b/a)=b/z := by
  field_simp

theorem deletion_step (x y q : ℝ)
    (_hy : 0 < y) (_hq : 0 ≤ q) (h : |x/y-1| ≤ q) :
    1-q ≤ x/y := by
  have hh := (abs_le.mp h).1
  linarith

theorem rooted_reserve (L gamma tau delta : ℝ)
    (hL : 0 ≤ L) (hγ : 0 ≤ gamma) (hτ : 0 ≤ tau)
    (h : 4*L*gamma+tau ≤ delta) :
    4*L*gamma ≤ delta ∧ tau ≤ delta := by
  constructor <;> nlinarith

theorem endpoint_young (a b : ℝ) :
    2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem parent_factor (k : ℕ) :
    k+1 ≤ 4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem geometric_increment (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1/4) :
    1/(1-2*t) ≤ 1+4*t := by
  have hz : 0 < 1-2*t := by linarith
  rw [div_le_iff₀ hz]
  nlinarith

theorem positive_factor (p a : ℝ) (_hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) : p*a ≤ a := by nlinarith

end CleanUnionGaussianDensityForest

#print axioms CleanUnionGaussianDensityForest.cut_normalization
#print axioms CleanUnionGaussianDensityForest.deletion_step
#print axioms CleanUnionGaussianDensityForest.rooted_reserve
#print axioms CleanUnionGaussianDensityForest.endpoint_young
#print axioms CleanUnionGaussianDensityForest.parent_factor
#print axioms CleanUnionGaussianDensityForest.geometric_increment
#print axioms CleanUnionGaussianDensityForest.positive_factor
