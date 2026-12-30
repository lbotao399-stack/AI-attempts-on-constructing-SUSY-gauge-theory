import XuGap.FilledSheet

/-!
# Charging anchored terms to their roots

An occurrence is assigned to exactly one root in the summation.
No disjointness of the supports and no partition of unity is used.
The assignment is only on the selected occurrences, which can be empty.
-/

noncomputable section
open scoped Classical
namespace XuGap.Filled

variable {ι Λ : Type}

structure Tickets (s : Finset ι) (x : ι → Entry Λ)
    (D : Sheet Λ) (E : D.root → Set D.index) (V : ℝ) where
  z : ↥s → D.root
  i : ↥s → D.index
  exact_entry : ∀ j : ↥s, x j = D.x (i j)
  eligible : ∀ j, i j ∈ E (z j)
  unique : ∀ a b, z a = z b → i a = i b → a = b
  count : ((s.attach.image z).card : ℝ) ≤ V

variable {s : Finset ι} {x : ι → Entry Λ} {D : Sheet Λ}
    {E : D.root → Set D.index} {V r b : ℝ}

theorem Tickets.bill (A : Tickets s x D E V)
    (h : D.bound E r b) (hb : 0 ≤ b) :
    ∑ j ∈ s, price r 2 (x j) ≤ V * b := by
  rw [← Finset.sum_attach s (fun j => price r 2 (x j))]
  refine fibres_const s.attach A.z (fun j => price r 2 (x j)) hb A.count ?_
  intro z _
  let u := s.attach.filter fun j => A.z j = z
  have he : (↑(u.image A.i) : Set D.index) ⊆ E z := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨a,ha,rfl⟩
    rw [← (Finset.mem_filter.mp ha).2]
    exact A.eligible a
  have hi : (u : Set ↥s).InjOn A.i := by
    intro a ha b hb' e
    exact A.unique a b ((Finset.mem_filter.mp ha).2.trans
      (Finset.mem_filter.mp hb').2.symm) e
  have H := h z (u.image A.i) he
  rw [Finset.sum_image hi] at H
  refine le_trans ?_ H
  exact Finset.sum_le_sum fun j _ => le_of_eq (congrArg (price r 2) (A.exact_entry j))

theorem Tickets.pay (A : Tickets s x D E V)
    (h : D.bound E r b) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∑ j ∈ s, price r 0 (x j) ≤ V * b :=
  (Finset.sum_le_sum fun j _ =>
    price_mono hr le_rfl (by norm_num : (0:ℝ) ≤ 2) (x j)).trans (A.bill h hb)

#print axioms XuGap.Filled.Tickets
#print axioms XuGap.Filled.Tickets.bill
#print axioms XuGap.Filled.Tickets.pay

end XuGap.Filled
