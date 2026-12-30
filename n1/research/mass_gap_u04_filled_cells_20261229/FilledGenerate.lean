import XuGap.FilledTree

/-!
# Deriving the analytic-step interface from hit derivations

Each mixed output is covered by one labelled linear part and
arbitrary higher orders. In this criterion no bound on the
size of the input arrays occurs in the premise.
-/

noncomputable section
namespace XuGap.Filled

variable {Λ : Type}

/-- Every *finite* selection can use its own splitting into orders. -/
def generated (D : Sheet Λ) (S : Scale) (l : ℕ) (D' : Sheet Λ) (r : ℝ) : Prop :=
  ∀ z, ∀ s : Finset D.index, (↑s : Set D.index) ⊆ D.crossSet z →
    ∃ (x : ℝ) (t : Finset ℕ) (y : ℕ → ℝ),
      (∑ i ∈ s, price r 4 (D.x i)) ≤ x + ∑ j ∈ t, y j ∧
      Funded D' r (fun _ => ∅) 1 (S.T l) x ∧
      ∀ j ∈ t, Funded D' r D'.localSet (j+2) (S.P l ^ (j+1)) (y j)

theorem Sheet.empty (D : Sheet Λ) (r : ℝ) : D.bound (fun _ => ∅) r 0 := by
  intro z s hs
  have he : s = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun _ hi => hs hi
  rw [he, Finset.sum_empty]

theorem generated.raw {D D' : Sheet Λ} {S : Scale} {l : ℕ} {r : ℝ}
    (h : generated D S l D' r) (hr : 0 ≤ r) : rawStep D S l D' r := by
  intro g q hg hq _ hl hm z s hs
  obtain ⟨x,t,y,hx,h1,h2⟩ := h z s hs
  have hu := h1.sum hr le_rfl hq (D'.empty r) hm
  rw [zero_add, pow_one] at hu
  exact ⟨t, hx.trans <| add_le_add hu <| Finset.sum_le_sum fun j hj =>
    (h2 j hj).sum hr hg hq hl hm⟩

#print axioms XuGap.Filled.generated
#print axioms XuGap.Filled.Sheet.empty
#print axioms XuGap.Filled.generated.raw

end XuGap.Filled
