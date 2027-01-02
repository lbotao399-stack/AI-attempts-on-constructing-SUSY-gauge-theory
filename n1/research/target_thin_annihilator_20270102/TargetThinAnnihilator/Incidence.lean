import TargetThinAnnihilator.Peel

/-! Exact edge criterion. A single incidence is allowed even if both ends belong to the same marked block. Two occurrences of a label count twice. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable {α : Type*} (S : α → List n) (F : α → Grass n)
def touches (a : α) (i j : n) : Prop := i ∈ S a ∨ j ∈ S a

def hits (S : α → List n) (i j : n) : List α → ℕ
  | [] => 0
  | a :: w => if i ∈ S a ∨ j ∈ S a then hits S i j w + 1 else hits S i j w

omit [Fintype n] in
theorem hits_zero (i j : n) (w : List α) :
    hits S i j w = 0 ↔ ¬(i ∈ region S w ∨ j ∈ region S w) := by
  induction w with
  | nil => simp [region, hits]
  | cons a w ih =>
    rw [region_cons, List.mem_append, List.mem_append, hits]
    split <;> simp only [Nat.succ_ne_zero, ih] <;> tauto

omit [Fintype n] in
theorem mask_entry (w : List α) (M : Matrix n n ℂ) (i j : n) :
    mask S w M i j = if hits S i j w ≤ 1 then M i j else 0 := by
  induction w generalizing M with
  | nil => simp [hits, mask]
  | cons a w ih =>
    rw [mask, Matrix.add_apply, ih, hits]
    simp only [strip, Matrix.sub_apply]
    by_cases ha : i ∈ S a ∨ j ∈ S a
    · by_cases hb : i ∈ region S w ∨ j ∈ region S w
      · have h : hits S i j w ≠ 0 := fun e => (hits_zero S i j w).mp e hb
        have hn : ¬ hits S i j w + 1 ≤ 1 := by omega
        simp [ha, hb, hn]
      · have h := (hits_zero S i j w).mpr hb
        simp [ha, hb, h]
    · simp [ha]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.touches
#print axioms TargetThinAnnihilator.hits
#print axioms TargetThinAnnihilator.hits_zero
#print axioms TargetThinAnnihilator.mask_entry
