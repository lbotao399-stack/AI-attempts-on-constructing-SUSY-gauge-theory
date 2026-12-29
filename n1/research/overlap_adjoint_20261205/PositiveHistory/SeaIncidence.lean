import SeaTelescoping

/-! The ordered pairing recursion spends the changed-end allowance
at each of the 2d original positions once, including repeated rows. -/

noncomputable section
open Finset
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1200000

variable {δ α : Type*}

theorem replaced_sum {k : ℕ} (v : Fin k → δ) (i : Fin k) (w : δ) (r : δ → ℝ) :
    r (v i) + ∑ j, r (Function.update v i w j) = r w + ∑ j, r (v j) := by
  have h : ∑ j ∈ univ.erase i, r (Function.update v i w j) =
           ∑ j ∈ univ.erase i, r (v j) := by
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← add_sum_erase _ (fun j => r (Function.update v i w j)) (mem_univ i),
    ← add_sum_erase _ (fun j => r (v j)) (mem_univ i),h,Function.update_self]
  ring

theorem incidence (r : δ → ℝ) (s : Finset α) (x y : α → δ → δ → ℂ)
    (h : ∀ v u, ∑ c ∈ s, ‖x c v u - y c v u‖ ≤ r v + r u)
    (d : ℕ) (p : Plan d) (f : Fin (2*d) → δ) :
    (∑ i, ∑ c ∈ s, ‖entries d p f (x c) i - entries d p f (y c) i‖)
      ≤ ∑ j, r (f j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let v := leading (k := 2*d) f
    let u := penultimate (k := 2*d) f
    let w := finalRow (k := 2*d) f
    have e : ∑ j, r (f j) = (∑ j, r (v j)) + (r u + r w) := by
      refine (Fin.sum_univ_add (a := 2*d) (b := 2) (fun j => r (f j))).trans ?_
      rw [Fin.sum_univ_two]
      rfl
    rw [e, Fin.sum_univ_succ]
    simp only [entries,Fin.cases_zero,Fin.cases_succ]
    cases hp : p.1 with
    | none =>
      simp only [line,rest]
      exact (add_le_add (h w u) (ih p.2 v)).trans (le_of_eq (by ring))
    | some j =>
      simp only [line,rest,neg_sub_neg]
      have hn : (∑ c ∈ s, ‖y c w (v j) - x c w (v j)‖) ≤ r w + r (v j) := by
        simpa only [norm_sub_rev (y _ _ _) (x _ _ _)] using h w (v j)
      refine (add_le_add hn (ih p.2 (Function.update v j u))).trans (le_of_eq ?_)
      rw [add_assoc,replaced_sum]
      ring

#print axioms XuGap.PositiveHistory.replaced_sum
#print axioms XuGap.PositiveHistory.incidence

end XuGap.PositiveHistory
