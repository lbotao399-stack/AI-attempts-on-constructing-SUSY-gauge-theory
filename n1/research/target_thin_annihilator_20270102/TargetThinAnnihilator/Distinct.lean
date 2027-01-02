import TargetThinAnnihilator.CutLetter

/-! The sum of the two sets of generators defines an exterior-algebra substitution. A repeated centered coordinate kills the entire term. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem combined_gen (i : n) :
    subst (first + second) (gen i) = center i := by
  rw [subst_gen]
  simp [first, second, center, raw, left, Matrix.one_apply]

theorem combined_word (w : List n) :
    subst (first + second) (word w) = centers w := by
  induction w with
  | nil => simp [word, centers]
  | cons i w ih =>
    have h : word (i :: w) = gen i * word w := by simp [word]
    rw [h, map_mul, combined_gen, ih, centers_cons]

theorem centers_repeat {w : List n} (h : ¬ w.Nodup) : centers w = 0 := by
  rw [← combined_word, word_repeat h, map_zero]

theorem centers_absent {i : n} {w : List n} (h : i ∉ w) :
    deriv (Sum.inl i) (centers w) = 0 := by
  induction w using List.reverseRecOn with
  | nil => simp [centers, Paper.deriv_one]
  | append_singleton l j ih =>
    rw [List.mem_append, not_or, List.mem_singleton] at h
    rw [centers_snoc, deriv_center, ih h.1, if_neg (by exact h.2), zero_mul, sub_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.combined_gen
#print axioms TargetThinAnnihilator.combined_word
#print axioms TargetThinAnnihilator.centers_repeat
#print axioms TargetThinAnnihilator.centers_absent
