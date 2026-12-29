import Mathlib.Data.Finset.Max
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open Finset

variable {ι κ : Type*}

/-- A tail count comparison implies a product comparison for any
increasing nonnegative reading. No distinction among equal lengths. -/
theorem sorted_product (s : Finset ι) (t : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (f : ℝ → ℝ) (mono : Monotone f)
    (nn : ∀ z, 0 ≤ f z) (eq : s.card = t.card)
    (tail : ∀ c : ℝ,
      (s.filter fun i => c < x i).card ≤ (t.filter fun i => c < y i).card) :
    (∏ i ∈ s, f (x i)) ≤ ∏ i ∈ t, f (y i) := by
  classical
  induction s using Finset.strongInductionOn generalizing t
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with he|hs
    · subst s
      have ht : t = ∅ := card_eq_zero.mp (by simpa using eq.symm)
      simp [ht]
    have ht : t.Nonempty := card_pos.mp (eq ▸ card_pos.mpr hs)
    obtain ⟨i,hi,mi⟩ := exists_max_image s x hs
    obtain ⟨j,hj,mj⟩ := exists_max_image t y ht
    have matching : ∀ c, c < x i → c < y j := by
      intro c hc
      have ls : 0 < (s.filter fun k => c < x k).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩
      obtain ⟨k,hk⟩ := card_pos.mp (ls.trans_le (tail c))
      obtain ⟨kt,ck⟩ := mem_filter.mp hk
      exact ck.trans_le (mj k kt)
    have smaller : ∀ c : ℝ,
        ((s.erase i).filter fun k => c < x k).card ≤
        ((t.erase j).filter fun k => c < y k).card := by
      intro c
      by_cases hc : c < x i
      · rw [filter_erase,filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hi,hc⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hj,matching c hc⟩)]
        exact Nat.sub_le_sub_right (tail c) 1
      have e : ((s.erase i).filter fun k => c < x k) = ∅ := by
        ext k
        rw [iff_false_intro (show k ∉ (∅ : Finset ι) by simp),iff_false]
        intro hk
        obtain ⟨hm,hg⟩ := mem_filter.mp hk
        exact hc (hg.trans_le (mi _ (mem_of_mem_erase hm)))
      simp [e]
    have rem := ih (s.erase i) (erase_ssubset hi) (t.erase j)
      (by rw [card_erase_of_mem hi,card_erase_of_mem hj,eq]) smaller
    have pair : x i ≤ y j := le_of_not_gt fun h => (lt_irrefl _ (matching _ h))
    rw [← mul_prod_erase s _ hi, ← mul_prod_erase t _ hj]
    exact mul_le_mul (mono pair) rem (prod_nonneg fun _ _ => nn _) (nn _)

/-- Each remaining component after deleting the long edges can contain
at most one late insertion. A component through the first site contains
none. The Option tag records that distinguished component. -/
theorem late_count (s : Finset ι) (edges : Finset κ)
    (label : ι → Option κ) (x : ι → ℝ) (D : ℝ)
    (first : ∀ i ∈ s, label i = none → x i ≤ D)
    (same : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → label i = label j → x i ≤ D ∨ x j ≤ D)
    (marked : ∀ i ∈ s, ∀ e, label i = some e → e ∈ edges) :
    (s.filter fun i => D < x i).card ≤ edges.card := by
  classical
  let u := s.filter fun i => D < x i
  have chosen : ∀ i ∈ u, ∃ e ∈ edges, label i = some e := by
    intro i hi
    obtain ⟨hs,hx⟩ := mem_filter.mp hi
    cases h : label i with
    | none => exact (not_le.mpr hx (first i hs h)).elim
    | some e => exact ⟨e,marked i hs e h,rfl⟩
  refine le_trans (b := (edges.image some).card) ?_ card_image_le
  apply card_le_card_of_injOn label
  · intro i hi
    obtain ⟨e,he,h⟩ := chosen i hi
    exact mem_image.mpr ⟨e,he,h.symm⟩
  intro i hi j hj hh
  by_contra ne
  obtain ⟨si,xi⟩ := mem_filter.mp hi
  obtain ⟨sj,xj⟩ := mem_filter.mp hj
  have ev := same i si j sj ne hh
  exact ev.elim (not_le.mpr xi) (not_le.mpr xj)

#print axioms Overlap.Spatial.sorted_product
#print axioms Overlap.Spatial.late_count

end Overlap.Spatial
