import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace OriginalActualNativeRootCoefficient
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section

def b (n:ℕ):ℝ := ∑ k∈Finset.range (n+1),signCoeff k*signCoeff (n-k)
def w (n:ℕ):ℝ := ∑ k∈Finset.range (n+1),(k:ℝ)*(signCoeff k*signCoeff (n-k))

theorem actual_weighted_reflect (n:ℕ): 2*w n=(n:ℝ)*b n := by
  unfold w b
  rw [two_mul]
  nth_rw 2 [←Finset.sum_range_reflect (fun k:ℕ=>(k:ℝ)*(signCoeff k*signCoeff (n-k))) (n+1)]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn:k≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hkn,Nat.cast_sub hkn]
  ring

theorem actual_weighted_successor (n:ℕ): w (n+1)=w n+(1/2:ℝ)*b n := by
  unfold w b
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Nat.succ_sub_succ_eq_sub,Nat.cast_add,Nat.cast_one,signCoeff]
  have h:(k:ℝ)+1≠0:=by positivity
  field_simp

theorem actual_conv_successor (n:ℕ): b (n+1)=b n := by
  have h0:=actual_weighted_reflect n
  have h1:=actual_weighted_reflect (n+1)
  have h2:=actual_weighted_successor n
  push_cast at h1
  have hz:(n:ℝ)+1≠0:=by positivity
  apply mul_left_cancel₀ hz
  nlinarith only [h0,h1,h2]

theorem actual_conv_one (n:ℕ): b n=1 := by
  induction n with
  | zero => simp [b,signCoeff]
  | succ n ih => rw [actual_conv_successor,ih]

end
end OriginalActualNativeRootCoefficient
#print axioms OriginalActualNativeRootCoefficient.actual_weighted_reflect
#print axioms OriginalActualNativeRootCoefficient.actual_weighted_successor
#print axioms OriginalActualNativeRootCoefficient.actual_conv_successor
#print axioms OriginalActualNativeRootCoefficient.actual_conv_one
