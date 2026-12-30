import Recon.Proof.SortedAverage

/-!
# The node `Count`: the weights of an invariant bound its dimension

The average over the diagonal signs annihilates words with one letter. A word with `m` letters has the weight `2m` plus the number of its spinors.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- Two letters bring four, and each spinor changes a weight by one. -/
theorem wt_bound (L : List Name) : 2 * (L.length : ℤ) + |lws L| + |rws L| ≤ wt L := by
  induction L with
  | nil => simp [lws, rws, wt]
  | cons a L ih =>
    have h₁ := abs_add (nlw a) (lws L)
    have h₂ := abs_add (nrw a) (rws L)
    have h₃ : |nlw a| ≤ a.2.2.1 0 + a.2.2.1 1 := by rw [nlw, abs_le]; constructor <;> omega
    have h₄ : |nrw a| ≤ a.2.2.2 0 + a.2.2.2 1 := by rw [nrw, abs_le]; constructor <;> omega
    have e₁ : lws (a :: L) = nlw a + lws L := by simp [lws]
    have e₂ : rws (a :: L) = nrw a + rws L := by simp [rws]
    have e₃ : (wt (a :: L) : ℤ) = a.2.2.1 0 + a.2.2.1 1 + (a.2.2.2 0 + a.2.2.2 1) + 2 + wt L := by simp [wt, Name.wt, Fin.sum_univ_two]
    rw [e₁, e₂, e₃, List.length_cons, Nat.cast_succ]
    linarith

/-- An invariant is a combination of words with at least two letters. -/
theorem low_two {N : ℕ} {x : Alg} (h : x ∈ Low N) : x ∈ Submodule.span ℂ (word '' {L | 2 ≤ L.length ∧ (∀ l ∈ L, l.Good) ∧ wt L ≤ N}) := by
  refine fix_mem h.1 (avD_inv (low_inv h)) ?_
  rintro L ⟨hn, hg, hw⟩
  match L, hn, hg, hw with
  | [l], _, _, _ => rw [av_one]; exact zero_mem _
  | l :: l' :: L, _, hg, hw => rw [avD_word]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨by simp, hg, hw⟩, rfl⟩)

/-- **The node `Count`.** -/
theorem count : Count := fun N l r x h hl hr hN => by
  have := select_rw (select_lw (low_two h) hl) hr
  rwa [show {L ∈ {L ∈ {L : List Name | 2 ≤ L.length ∧ (∀ l ∈ L, l.Good) ∧ wt L ≤ N} | lws L = l} | rws L = r} = ∅ from ?_, Set.image_empty,
    Submodule.span_empty, Submodule.mem_bot] at this
  refine Set.eq_empty_of_forall_not_mem ?_
  rintro L ⟨⟨⟨h2, -, hw⟩, rfl⟩, rfl⟩
  have := wt_bound L
  omega

example : Count := count

end Recon.Free

#print axioms Recon.Free.count
