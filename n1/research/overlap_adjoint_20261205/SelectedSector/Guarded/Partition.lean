import Guarded.Record

/-! The branch weights give an exact partition of one on every field. Failed, principal and individual companion choices are mutually exclusive in the label. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T) (g : Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)

include hi hr in
theorem branch_nonneg (b : branches g) : 0 ≤ branch blocked g inner rare x b := by
  have h : profile g inner x ∈ Set.Icc (0:ℝ) 1 :=
    prod_unit _ (fun i => hi (g.guards.get i))
  have nn (i) : 0 ≤ telescopeAt g rare x i :=
    share_nonneg _ (fun j => hr (g.guards.get j)) i
  rcases b with _|(_|i) <;> simp only [branch] <;> split
  · exact le_rfl
  · exact zero_le_one
  · exact h.1
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr h.2) (nn i)
  · exact le_rfl

include inside in
theorem companion_mass (good : remote blocked g) :
    ∑ i, branch blocked g inner rare x (some (some i)) = 1 - profile g inner x := by
  simp only [branch, if_pos good,telescopeAt,← Finset.mul_sum,telescope]
  have h := small_plateau (fun i => rare (g.guards.get i) x)
    (fun i => inner (g.guards.get i) x) (fun i => inside (g.guards.get i))
  unfold profile
  linear_combination -h

include inside in
theorem branch_total : ∑ b, branch blocked g inner rare x b = 1 := by
  rw [Fintype.sum_option,Fintype.sum_option]
  by_cases good : remote blocked g
  · rw [companion_mass blocked g inner rare x inside good]
    simp [branch,good]
  · simp [branch,good]

theorem event {E : J → Prop} (vanish : ∀ j, ¬ E j → rare j x = 1)
    (b : branches g) (nz : branch blocked g inner rare x b ≠ 0) (j : J)
    (sel : representative g b = some j) : E j := by
  rcases b with _|(_|i) <;> simp [representative] at sel
  subst j
  by_contra h
  have zero : telescopeAt g rare x i = 0 := share_zero _ i (vanish _ h)
  exact nz (by simp [branch,zero])

end
end XuGap.Guarded
#print axioms XuGap.Guarded.branch_nonneg
#print axioms XuGap.Guarded.companion_mass
#print axioms XuGap.Guarded.branch_total
#print axioms XuGap.Guarded.event
