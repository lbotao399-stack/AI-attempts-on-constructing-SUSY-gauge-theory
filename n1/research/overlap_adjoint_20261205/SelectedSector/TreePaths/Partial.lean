import TreePaths.Ordered

/-! A prefix of a single signed leg is that same leg with a shorter displacement. An empty prefix works for either sign. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}

theorem single {u : ℤ} (h : p <+: axisRoute i u) :
    ∃ w : ℤ, axisRoute i w = p ∧ |w| ≤ |u| := by
  have e := prefix_iff_eq_take.mp h
  have l := h.length_le
  rw [axisRoute,length_replicate] at l
  rw [axisRoute,take_replicate,min_eq_left l] at e
  by_cases hu : u < 0
  · refine ⟨-(p.length:ℤ),?_,?_⟩
    · by_cases hp : p.length = 0
      · simp [List.length_eq_zero_iff.mp hp,axisRoute]
      · rw [axisRoute,if_pos (by omega),Int.natAbs_neg,Int.natAbs_natCast]
        rw [if_pos hu] at e; exact e.symm
    · rw [abs_neg,abs_of_nonneg (by omega : (0:ℤ) ≤ p.length),abs_of_neg hu]
      omega
  · refine ⟨p.length,?_,?_⟩
    · rw [axisRoute,if_neg (by omega),Int.natAbs_natCast]
      rw [if_neg hu] at e; exact e.symm
    · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ p.length),abs_of_nonneg (by omega : 0 ≤ u)]
      omega

theorem zero (a : List (Fin 4)) : traverse a (fun _ => 0) = [] := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [step,axisRoute,ih]

theorem either {r : List Step} (h : p <+: q ++ r) :
    p <+: q ∨ ∃ t, t <+: r ∧ p = q ++ t := by
  rcases prefix_or_prefix_of_prefix h (prefix_append q r) with a|⟨t,rfl⟩
  · exact Or.inl a
  obtain ⟨u,e⟩ := h
  rw [List.append_assoc] at e
  exact Or.inr ⟨t,⟨u,List.append_cancel_left e⟩,rfl⟩

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.single
#print axioms XuGap.TreePaths.zero
#print axioms XuGap.TreePaths.either
