import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded

/-! # Symmetric nonnegative sums on strictly ordered lists

Strict decrease determines the original order of all positions. This
remains true if two different labels can have the same time, since such
a tie cannot occur within an admitted list.
-/
namespace Paper.Occupied
open Finset

private theorem ordered_permutation_unique {ι : Type*} {j : ℕ} (t : ι → ℝ)
    {v w : Fin j → ι} (hv : StrictAnti (t ∘ v)) (hw : StrictAnti (t ∘ w))
    {p q : Equiv.Perm (Fin j)} (h : v ∘ p = w ∘ q) :
    p = q ∧ v = w := by
  let k (i : Fin j) := p (q.symm i)
  have he (i : Fin j) : v (k i) = w i := by
    simpa only [k,Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (q.symm i)
  have hk : StrictMono k := by
    intro a b hab
    apply hv.lt_iff_gt.mp
    simp only [Function.comp_apply,he]
    exact hw hab
  have hid : k = id := le_antisymm hk.le_id hk.id_le
  constructor
  · apply Equiv.ext
    intro i
    simpa only [k,Equiv.symm_apply_apply,id_eq] using congrFun hid (q i)
  · funext i
    simpa only [hid,id_eq] using he i

/-- The set of lists may satisfy additional restrictions besides time order. -/
theorem order_variation {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}
    (t : ι → ℝ) (f : (Fin j → ι) → ℝ) (hp : ∀ v, 0 ≤ f v)
    (hs : ∀ v (e : Equiv.Perm (Fin j)), f (v ∘ e) = f v)
    (S : Finset (Fin j → ι)) (ho : ∀ v ∈ S, StrictAnti (t ∘ v)) :
    (j.factorial : ℝ) * (∑ v ∈ S, f v) ≤ ∑ v, f v := by
  let T := (univ : Finset (Equiv.Perm (Fin j))) ×ˢ S
  let g : Equiv.Perm (Fin j) × (Fin j → ι) → (Fin j → ι) := fun p => p.2 ∘ p.1
  have hg : Set.InjOn g (↑T) := by
    rintro ⟨p,v⟩ hv ⟨q,w⟩ hw he
    change v ∘ p = w ∘ q at he
    obtain ⟨hpq,hvw⟩ := ordered_permutation_unique t
      (ho v (mem_product.mp hv).2) (ho w (mem_product.mp hw).2) he
    exact Prod.ext hpq hvw
  calc
    _ = ∑ p ∈ T, f (g p) := by
      unfold T
      rw [Finset.sum_product]
      simp only [g,hs,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
        Fintype.card_fin,nsmul_eq_mul]
    _ = ∑ v ∈ T.image g, f v := by rw [Finset.sum_image hg]
    _ ≤ ∑ v, f v :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hp v

open scoped Classical in
theorem order_variation_all {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}
    (t : ι → ℝ) (f : (Fin j → ι) → ℝ) (hp : ∀ v, 0 ≤ f v)
    (hs : ∀ v (e : Equiv.Perm (Fin j)), f (v ∘ e) = f v) :
    (j.factorial : ℝ) *
      (∑ v : Fin j → ι, if StrictAnti (t ∘ v) then f v else 0) ≤ ∑ v, f v := by
  rw [← Finset.sum_filter]
  exact order_variation t f hp hs _ fun _ hv => (mem_filter.mp hv).2

end Paper.Occupied
