import TargetThinAnnihilator.Partners

/-! A distinct bare list pays for at most half its entries. Each possible contraction consumes a disjoint pair at one site and color. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def paired : List (Component N) → Finset (Component N)
  | [] => ∅
  | i::P => if partner i ∈ P then insert i (insert (partner i) (paired P)) else paired P

theorem paired_mem {P : List (Component N)} {i : Component N} (h : i ∈ paired P) :
    i ∈ P ∧ partner i ∈ P := by
  induction P with
  | nil => simp [paired] at h
  | cons j P ih =>
    have old (he : i ∈ paired P) : i ∈ j::P ∧ partner i ∈ j::P :=
      ⟨.tail _ (ih he).1, .tail _ (ih he).2⟩
    rw [paired] at h
    split at h
    next hj =>
      simp only [Finset.mem_insert] at h
      rcases h with rfl | rfl | he
      · exact ⟨.head _, .tail _ hj⟩
      · rw [partner_partner]
        exact ⟨.tail _ hj, .head _⟩
      · exact old he
    next => exact old h

theorem paired_card {P : List (Component N)} (h : P.Nodup) :
    (paired P).card = 2 * countCuts P [] := by
  induction P with
  | nil => simp [paired, countCuts]
  | cons i P ih =>
    obtain ⟨hi,hp⟩ := List.nodup_cons.mp h
    rw [paired, countCuts, List.append_nil]
    split
    next hq =>
      have ha : partner i ∉ paired P := fun he =>
        hi (by simpa only [partner_partner] using (paired_mem he).2)
      have hb : i ∉ insert (partner i) (paired P) := by
        rw [Finset.mem_insert, not_or]
        exact ⟨(partner_ne i).symm, fun he => hi (paired_mem he).1⟩
      rw [Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem ha, ih hp]
      omega
    next => simp [ih hp]

theorem count_half {P : List (Component N)} (h : P.Nodup) :
    countCuts P [] ≤ P.length / 2 := by
  have hs : paired P ⊆ P.toFinset := fun _ hi => List.mem_toFinset.mpr (paired_mem hi).1
  have he := Finset.card_le_card hs
  rw [paired_card h, List.toFinset_card_of_nodup h] at he
  omega

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.paired
#print axioms TargetThinAnnihilator.paired_mem
#print axioms TargetThinAnnihilator.paired_card
#print axioms TargetThinAnnihilator.count_half
