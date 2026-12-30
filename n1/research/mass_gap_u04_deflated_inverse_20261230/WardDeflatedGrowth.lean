import XuGap.WardDeflatedIncidence

/-!
# An exact adjacent-degree formula after fractional deletion
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

def remaining (z : I → ℝ) := 1 + ∑ i, x i * (1-z i)

def action (q : ℕ) (u : Finset I) (y : ℝ) := if u.card ≤ q then y else 0

omit [Fintype I] in
theorem erase_action (q : ℕ) (u : Finset I) (i : I) (hi : i ∈ u) (y : ℝ) :
    action q (u.erase i) y = action (q+1) u y := by
  rw [action,action,Finset.card_erase_of_mem hi]
  have he : u.card - 1 ≤ q ↔ u.card ≤ q+1 := by omega
  simp only [he]

theorem degree_identity (z : I → ℝ) (q : ℕ) :
    (∑ u : Finset I, action q u
      (item x u * (1 + ∑ i ∈ uᶜ, x i * (1-z i)))) =
    totalThrough x q +
      ∑ u : Finset I, action (q+1) u (item x u * ∑ i ∈ u, (1-z i)) := by
  have hi := incidence x (fun u i => action q u (1-z i))
  calc
    _ = totalThrough x q + ∑ u : Finset I, item x u *
        ∑ i ∈ uᶜ, x i * action q u (1-z i) := by
      unfold totalThrough
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : u.card ≤ q <;> simp [action,h,mul_add]
    _ = _ := by
      rw [hi]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_congr (s₁ := u) rfl (fun i h => erase_action q u i h (1-z i))]
      by_cases h : u.card ≤ q+1 <;> simp [action,h]

#print axioms XuGap.WardDeflated.remaining
#print axioms XuGap.WardDeflated.action
#print axioms XuGap.WardDeflated.erase_action
#print axioms XuGap.WardDeflated.degree_identity

end XuGap.WardDeflated
