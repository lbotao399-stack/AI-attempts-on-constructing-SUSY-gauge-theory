import XuGap.WardImbalanceModulo

/-!
# The positive Fejér kernel detects an arbitrary index atom
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

def line (s a x : ℝ) := Real.cos (s*(x-a)/2)

def spot (a x : ℝ) := 1 - occupied (x-a)

def tone (t : ℝ) (i j : ℕ) := ((i:ℝ) - j) * t

def kernel (n : ℕ) (t a x : ℝ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, line (tone t i j) a x

theorem kernel_square (n : ℕ) (t a x : ℝ) :
    kernel n t a x =
      (∑ i ∈ Finset.range n, Real.cos ((i:ℝ)*t*(x-a)/2))^2 +
      (∑ i ∈ Finset.range n, Real.sin ((i:ℝ)*t*(x-a)/2))^2 := by
  rw [kernel,pow_two,pow_two,Finset.sum_mul_sum,Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [line,tone,show ((i:ℝ)-j)*t*(x-a)/2 =
    i*t*(x-a)/2-j*t*(x-a)/2 by ring,Real.cos_sub]

theorem kernel_diag (n : ℕ) (t a : ℝ) : kernel n t a a = (n:ℝ)^2 := by
  simp [kernel,line,pow_two]

theorem kernel_spot (n : ℕ) (t a x : ℝ) :
    (n:ℝ)^2 * spot a x ≤ kernel n t a x := by
  unfold spot occupied
  by_cases h : x-a = 0
  · rw [if_pos h,sub_zero,mul_one,sub_eq_zero.mp h,kernel_diag]
  rw [if_neg h,sub_self,mul_zero,kernel_square]
  positivity

#print axioms XuGap.WardImbalance.line
#print axioms XuGap.WardImbalance.spot
#print axioms XuGap.WardImbalance.tone
#print axioms XuGap.WardImbalance.kernel
#print axioms XuGap.WardImbalance.kernel_square
#print axioms XuGap.WardImbalance.kernel_diag
#print axioms XuGap.WardImbalance.kernel_spot

end XuGap.WardImbalance
