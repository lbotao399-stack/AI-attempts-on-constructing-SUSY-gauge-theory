import PatchGap.Color

/-! Submultiplicativity of the sum of the value and first derivative norms. The two mixed terms retain their noncommuting order. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

variable {X Y U V X' Y' U' V' : Mat2} {A D B L : ℝ}

theorem pair_bound (x y u v : Mat2) :
    ‖x*u‖ + ‖y*u + x*v‖ ≤ (‖x‖ + ‖y‖) * (‖u‖ + ‖v‖) := by
  have p := (norm_add_le (y*u) (x*v)).trans (add_le_add (norm_mul_le y u) (norm_mul_le x v))
  nlinarith only [p,norm_mul_le x u,mul_nonneg (norm_nonneg y) (norm_nonneg v)]

theorem pair_error (x y u v x' y' u' v' : Mat2) :
    ‖x*u-x'*u'‖ + ‖(y*u+x*v)-(y'*u'+x'*v')‖ ≤
      (‖x‖+‖y‖)*(‖u-u'‖+‖v-v'‖) + (‖x-x'‖+‖y-y'‖)*(‖u'‖+‖v'‖) := by
  have a : x*u-x'*u' = x*(u-u') + (x-x')*u' := by
    rw [mul_sub,sub_mul]; abel
  have b : (y*u+x*v)-(y'*u'+x'*v') =
      y*(u-u')+x*(v-v') + ((y-y')*u'+(x-x')*v') := by
    simp only [mul_sub,sub_mul]
    abel
  rw [a,b]
  have h := add_le_add (norm_add_le (x*(u-u')) ((x-x')*u'))
    (norm_add_le (y*(u-u')+x*(v-v')) ((y-y')*u'+(x-x')*v'))
  exact h.trans (by
    linarith only [pair_bound x y (u-u') (v-v'),pair_bound (x-x') (y-y') u' v'])

structure Bound (x y x' y' : Mat2) (A D : ℝ) : Prop where
  size : ‖x‖ + ‖y‖ ≤ A
  flat : ‖x'‖ + ‖y'‖ ≤ A
  error : ‖x-x'‖ + ‖y-y'‖ ≤ D

theorem Bound.mul (h : Bound X Y X' Y' A D) (k : Bound U V U' V' B L) :
    Bound (X*U) (Y*U+X*V) (X'*U') (Y'*U'+X'*V') (A*B) (A*L+D*B) := by
  have p := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h.size
  have q := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h.error
  refine ⟨(pair_bound _ _ _ _).trans (mul_le_mul h.size k.size (by positivity) p),
    (pair_bound _ _ _ _).trans (mul_le_mul h.flat k.flat (by positivity) p),
    (pair_error _ _ _ _ _ _ _ _).trans ?_⟩
  exact add_le_add (mul_le_mul h.size k.error (by positivity) p)
    (mul_le_mul h.error k.flat (by positivity) q)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.pair_bound
#print axioms XuGap.PatchGap.pair_error
#print axioms XuGap.PatchGap.Bound
#print axioms XuGap.PatchGap.Bound.mul
