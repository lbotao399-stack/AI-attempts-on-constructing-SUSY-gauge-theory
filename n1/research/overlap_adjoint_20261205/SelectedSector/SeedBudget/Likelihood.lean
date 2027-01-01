import SeedBudget.Density

/-! The H1 roster is fixed by geometry. Bond probabilities may depend on the entire chosen frame sample. Deleted keys have density one. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

variable {I B J T : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq B] [Nonempty J] [Nonempty T]
    (frame : I → Density J) (bond : (I → J) → B → Density T)

def likelihood (a : I → J) (b : B → T) : I ⊕ B → ℝ :=
  Sum.elim (fun i => (frame i).read (a i)) (fun e => (bond a e).read (b e))

omit [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] [Nonempty J] [Nonempty T] in
theorem likelihood_charge (a : I → J) (b : B → T) (k : I ⊕ B) :
    0 ≤ likelihood frame bond a b k ∧
      likelihood frame bond a b k ≤ (max (Fintype.card J) (Fintype.card T):ℕ) := by
  rw [Nat.cast_max]
  cases k with
  | inl i => exact ⟨(frame i).positive _,le_max_of_le_left ((frame i).bound _)⟩
  | inr e => exact ⟨(bond a e).positive _,le_max_of_le_right ((bond a e).bound _)⟩

def retained {K : Type} [Fintype K] (s : Finset (I ⊕ B)) (k : I ⊕ B) (d : Density K) :
    Density K := if k ∈ s then d else minimizing K

omit [Nonempty J] [Nonempty T] in
theorem retained_product (s : Finset (I ⊕ B)) (a : I → J) (b : B → T) :
    (∏ k ∈ s, likelihood frame bond a b k) =
      (∏ i, (retained s (.inl i) (frame i)).read (a i)) *
        ∏ e, (retained s (.inr e) (bond a e)).read (b e) := by
  rw [← Finset.univ_inter s,← Finset.filter_mem_eq_inter,Finset.prod_filter,Fintype.prod_sum_type]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,likelihood,Sum.elim_inl,Sum.elim_inr]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro k _ <;>
    unfold retained <;> split <;> simp [minimizing, *]

theorem normalized (s : Finset (I ⊕ B)) :
    (∑ a : I → J, (∑ b : B → T, ∏ k ∈ s, likelihood frame bond a b k) /
      Fintype.card (B → T)) / Fintype.card (I → J) = (1:ℝ) := by
  have e (a : I → J) : (∑ b : B → T, ∏ k ∈ s, likelihood frame bond a b k) /
      Fintype.card (B → T) = (∏ i, (retained s (.inl i) (frame i)).read (a i)) := by
    simp_rw [retained_product,← Finset.mul_sum,mul_div_assoc]
    rw [reference (fun i => retained s (.inr i) (bond a i)),mul_one]
  simp_rw [e]
  exact reference _

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.likelihood
#print axioms XuGap.SeedBudget.likelihood_charge
#print axioms XuGap.SeedBudget.retained
#print axioms XuGap.SeedBudget.retained_product
#print axioms XuGap.SeedBudget.normalized
