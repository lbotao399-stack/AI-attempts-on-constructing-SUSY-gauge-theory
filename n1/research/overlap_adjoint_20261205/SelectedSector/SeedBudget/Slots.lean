import SeedBudget.Halo

/-! Only local incidence at a site is supplied. A witness may be any of the actual anchors, with all endpoint and decision tests retained. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

variable {Y I J : Type} {k : ℕ} {s : Finset I} {a : I → Finset Y}

def slots (s : Finset I) (a : I → Finset Y) (k : ℕ) : Prop := by
  classical exact ∀ x, (s.filter (fun i => x ∈ a i)).card ≤ k

theorem of_injection [Fintype J] (code : Y → I → J)
    (hinj : ∀ x i, i ∈ s → x ∈ a i → ∀ j, j ∈ s → x ∈ a j → code x i = code x j → i = j) :
    slots s a (Fintype.card J) := by
  classical
  intro x
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (code x) (fun _ _ => Finset.mem_univ _)
  intro i hi j hj e
  obtain ⟨his,hix⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjs,hjx⟩ := Finset.mem_filter.mp hj
  exact hinj x i his hix j hjs hjx e

theorem counted (h : slots s a k) (R : Finset Y) (q : Finset I)
    (hw : ∀ i ∈ q, i ∈ s ∧ ∃ x ∈ R, x ∈ a i) :
    (q.card : ℝ) ≤ k * (R.card : ℝ) := by
  classical
  let f := fun x => s.filter (fun i => x ∈ a i)
  have inc : q ⊆ R.biUnion f := by
    intro i hi
    obtain ⟨hs,x,hx,he⟩ := hw i hi
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hs,he⟩⟩
  refine (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card inc)).trans ?_
  exact union_bound (fun x _ => Nat.cast_le.mpr (h x))

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.slots
#print axioms XuGap.SeedBudget.of_injection
#print axioms XuGap.SeedBudget.counted
