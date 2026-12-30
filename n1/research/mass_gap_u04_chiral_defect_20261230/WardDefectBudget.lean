import XuGap.WardDefectLimit

/-!
# At most q singular values need to be raised

The witness set has the least levels with multiplicities and is
unchanged by arbitrary relabelling up to choices inside a tie.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ)

theorem budget {q : ℕ} {l b z a : ℝ} (hl : 0 ≤ l) (hf : ∀ i, l ≤ f i)
    (hb : 0 < b) (hlb : l ≤ b)
    (h : ∀ x : ℝ, 0 < x → l ≤ x → x ^ q * z ≤ a * ∏ i, max x (f i)) :
    ∃ u : Finset I, u.card = min q (below f b).card ∧
      (∀ i ∈ u, f i < b) ∧ (∀ i ∈ u, ∀ j ∈ uᶜ, f i ≤ f j) ∧
      b ^ q * z ≤ a * raised f u b := by
  by_cases hq : q < (below f b).card
  · obtain ⟨u,hc,t,ht,htb,hs,hr⟩ := place f hf hq
    refine ⟨u,hc.trans (min_eq_left hq.le).symm,fun i hi => (hs i hi).trans_lt htb,
      fun i hi j hj => (hs i hi).trans (hr j hj),?_⟩
    have hw := cancel_cut f u hl ht hs hr (by rw [hc]; exact h)
    rw [raised,hc,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left hw (pow_nonneg hb.le _)
  · have hs : ∀ i ∈ below f b, f i < b := fun i => (mem_below f b i).mp
    have hr : ∀ j ∈ (below f b)ᶜ, b ≤ f j :=
      fun j hj => le_of_not_gt (fun hlt => mem_compl.mp hj ((mem_below f b j).mpr hlt))
    refine ⟨below f b,(min_eq_right (le_of_not_gt hq)).symm,hs,
      fun i hi j hj => (hs i hi).le.trans (hr j hj),?_⟩
    rw [← on_cut _ _ _ (fun i hi => (hs i hi).le) hr]
    exact h b hb hlb

#print axioms XuGap.WardDefect.budget

end XuGap.WardDefect
