import ActualOldNativeFiniteOpLineJetBound432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open ActualOldNativeFiniteOpLineJetBound432
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
theorem actualOldNativeFiniteOpLineJetPow432(A:ℝ→Op n)(t M:ℝ)(hM:0≤M)
    (h:ActualOldNativeFiniteOpLineJetBound432 A t M M M)(k:ℕ):
    ActualOldNativeFiniteOpLineJetBound432 (fun s=>(A s)^k) t (M^k) ((k:ℝ)*M^k) ((k:ℝ)^2*M^k):=by
  induction k with
  | zero=>
    simpa only [pow_zero,Nat.cast_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] using
      (const (1:Op n) t 1 (by norm_num) ActualOldNativeFiniteOpPrice432.one)
  | succ k ih=>
    have hp:=ih.mul h
    simp only [pow_succ] 
    convert hp using 1 <;> push_cast <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFiniteOpLineJetPow432
