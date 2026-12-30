import XuGap.WardTaperComparison

/-!
# The cost of an additional label on a charge-neutral scalar
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardTaper

theorem product_le {s : ℝ} (hs : 0 ≤ s) (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ s) :
    0 ≤ l.prod ∧ l.prod ≤ s ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact ⟨mul_nonneg ha.1 hl.1,mul_le_mul ha.2 hl.2 hl.1 hs⟩

theorem extra_name {s T : ℝ} (hs : 0 ≤ s) (hst : s ≤ T)
    {l : List ℝ} (hne : l ≠ []) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ s) :
    T*l.prod ≤ s*T^l.length := by
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons a l =>
    have ha := h a List.mem_cons_self
    have hl := product_le (hs.trans hst) l (fun x hx =>
      let hx' := h x (List.mem_cons_of_mem a hx)
      ⟨hx'.1,hx'.2.trans hst⟩)
    rw [List.prod_cons,List.length_cons,pow_succ',mul_left_comm s]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha.2 hl.2 hl.1 hs) (hs.trans hst)

#print axioms XuGap.WardTaper.product_le
#print axioms XuGap.WardTaper.extra_name

end XuGap.WardTaper
