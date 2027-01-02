import TargetThinAnnihilator.Distinct

/-! An auxiliary derivative is zero or a single ordered subword with unit phase. In particular it carries no factor proportional to the length. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem single_cut (i : n) (w : List n) :
    deriv (Sum.inl i) (centers w) = 0 ∨
    ∃ (v : List n) (z : ℂ), v.Sublist w ∧ v.length + 1 = w.length ∧ (∀ j ∈ w, j ≠ i → j ∈ v) ∧ ‖z‖ = 1 ∧
      deriv (Sum.inl i) (centers w) = z • centers v := by
  induction w using List.reverseRecOn with
  | nil => left; simp [centers, Paper.deriv_one]
  | append_singleton l j ih =>
    by_cases hd : (l ++ [j]).Nodup
    · rw [centers_snoc, deriv_center]
      by_cases hij : i = j
      · subst i
        have hj : j ∉ l := by
          have h := (List.nodup_append.mp hd).2.2
          exact fun he => h j he j (List.mem_singleton_self j) rfl
        right
        refine ⟨l, 1, List.sublist_append_left _ _, by simp, ?_, norm_one, ?_⟩
        · intro u hu hne
          exact (List.mem_append.mp hu).resolve_right (by simpa using hne)
        · simp [centers_absent hj]
      · rw [if_neg (by exact hij), zero_sub]
        rcases ih with he | ⟨v,z,hv,he,hm,hz,hc⟩
        · left; rw [he, zero_mul, neg_zero]
        · right
          refine ⟨v ++ [j], -z, hv.append_right _, ?_, ?_, by rwa [norm_neg], ?_⟩
          · simp only [List.length_append, List.length_singleton]; omega
          · intro u hu hne
            exact List.mem_append.mpr ((List.mem_append.mp hu).imp_left fun hg => hm u hg hne)
          · rw [centers_snoc, hc, smul_mul_assoc, neg_smul]
    · left; rw [centers_repeat hd, map_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.single_cut
