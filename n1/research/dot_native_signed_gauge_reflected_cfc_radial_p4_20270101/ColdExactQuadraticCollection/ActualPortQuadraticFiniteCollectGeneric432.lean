import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Paper
open Finset
open scoped BigOperators
theorem actualPortQuadraticFiniteCollectGeneric432 {A ι p q:Type*}
    [Semiring A][Algebra ℂ A][Fintype ι][Fintype p][Fintype q]
    (W:ι→ℂ)(K:ι→p→ℂ)(L:ι→q→ℂ)(a:p→A)(b:q→A):
    (∑h,W h • ((∑x,K h x • a x)*(∑y,L h y • b y))) =
      ∑x,∑y,(∑h,W h*K h x*L h y) • (a x*b y) := by
  classical
  let H(h:ι)(x:p)(y:q):A := (W h*K h x*L h y) • (a x*b y)
  calc
    _ = ∑h,∑x,∑y,H h x y := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [smul_mul_smul_comm,smul_smul]
      simp only [H,mul_assoc]
    _ = ∑x,∑h,∑y,H h x y := Finset.sum_comm
    _ = ∑x,∑y,∑h,H h x y := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.sum_comm
    _ = _ := by simp only [H,Finset.sum_smul]
end Paper
#print axioms Paper.actualPortQuadraticFiniteCollectGeneric432
