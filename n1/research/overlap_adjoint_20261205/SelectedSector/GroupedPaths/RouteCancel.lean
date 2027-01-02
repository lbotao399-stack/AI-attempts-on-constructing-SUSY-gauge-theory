import GroupedPaths.RouteSwaps

/-! The cancellation of two directed segments is exact. It applies to arbitrary sign choices, including negative lifted displacement across a seam. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851

theorem cancel_axes (s : Step) (m n : ℕ) :
    Sorts (List.replicate m s ++ List.replicate n (reverseStep s))
      (List.replicate (m-n) s ++ List.replicate (n-m) (reverseStep s)) 0 := by
  induction m generalizing n with
  | zero => simpa using Sorts.same (List.replicate n (reverseStep s))
  | succ m ih =>
    cases n with
    | zero => simpa using Sorts.same (List.replicate (m+1) s)
    | succ n =>
      rw [List.replicate_add, List.replicate_succ (n := n),
        Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      have h := ((Sorts.cancel s).right (List.replicate n (reverseStep s))).left (List.replicate m s)
      rw [List.append_assoc]
      exact h.then_do (ih n)

theorem axis_add (j : Fin 4) (z w : ℤ) :
    Sorts (axisRoute j z ++ axisRoute j w) (axisRoute j (z+w)) 0 := by
  unfold axisRoute
  split_ifs with hz hw ht ht hw ht ht
  · rw [show (z+w).natAbs = z.natAbs+w.natAbs by omega, List.replicate_add]
    exact Sorts.same _
  · omega
  · have h := cancel_axes (.inr j) z.natAbs w.natAbs
    rw [show w.natAbs - z.natAbs = 0 by omega,
        show z.natAbs-w.natAbs = (z+w).natAbs by omega, List.replicate_zero, List.append_nil] at h
    exact h
  · have h := cancel_axes (.inr j) z.natAbs w.natAbs
    rw [show z.natAbs - w.natAbs = 0 by omega,
        show w.natAbs-z.natAbs = (z+w).natAbs by omega, List.replicate_zero, List.nil_append] at h
    exact h
  · have h := cancel_axes (.inl j) z.natAbs w.natAbs
    rw [show z.natAbs - w.natAbs = 0 by omega,
        show w.natAbs-z.natAbs = (z+w).natAbs by omega, List.replicate_zero, List.nil_append] at h
    exact h
  · have h := cancel_axes (.inl j) z.natAbs w.natAbs
    rw [show w.natAbs - z.natAbs = 0 by omega,
        show z.natAbs-w.natAbs = (z+w).natAbs by omega, List.replicate_zero, List.append_nil] at h
    exact h
  · omega
  · rw [show (z+w).natAbs = z.natAbs+w.natAbs by omega, List.replicate_add]
    exact Sorts.same _

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.cancel_axes
#print axioms XuGap.GroupedPaths.axis_add
