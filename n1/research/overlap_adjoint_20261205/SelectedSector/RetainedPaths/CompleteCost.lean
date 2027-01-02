import RetainedPaths.ScaledWord

/-! Sum the separate suprema over fields, then over all labels and all exterior outputs. The nonnegative series also selects a fixed countable support. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)

variable [Fintype Y] [LinearOrder Y] {B s b h χ : ℝ}

theorem complete_cost (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) :
    let f := fun τ => ∑ y, envelope A C k h χ τ y
    Summable f ∧ (∑' τ, f τ) ≤ (slotBudget k s b h χ B / h) ^ n := by
  intro f
  have w := price_total A C k ha hh.le hs o p b χ
  have t := w.1.div_const (h^n)
  have g := envelope_le A C k ha hh hc hs o q
  have sum : Summable f := Summable.of_nonneg_of_le (fun τ =>
    Finset.sum_nonneg (fun y _ => envelope_nonneg A C k ha hc h τ y)) g t
  refine ⟨sum,(sum.tsum_le_tsum g t).trans ?_⟩
  rw [tsum_div_const,div_pow]
  exact div_le_div_of_nonneg_right w.2 (pow_nonneg hh.le _)

def active (h χ : ℝ) := Function.support (fun τ => ∑ y, envelope A C k h χ τ y)

theorem active_countable (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) :
    Countable ↥(active A C k h χ) :=
  (complete_cost A C k ha hh hc hs o p q).1.countable_support.to_subtype

theorem supported (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ)
    (o : A.cap s) (q : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (x : Ω) (y : Finset Y) :
    Function.support (fun τ => scaled A C k h τ x y) ⊆ active A C k h χ := by
  intro τ ht
  have u := (le_mul_of_one_le_left (norm_nonneg _)
    (weight_ge A C k ha hc τ)).trans (envelope_ge A C k ha hh hc o q τ x y)
  exact ne_of_gt (((norm_pos_iff.mpr ht).trans_le u).trans_le
    (Finset.single_le_sum (f := envelope A C k h χ τ)
      (fun y _ => envelope_nonneg A C k ha hc h τ y) (Finset.mem_univ y)))

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.complete_cost
#print axioms XuGap.RetainedPaths.active
#print axioms XuGap.RetainedPaths.active_countable
#print axioms XuGap.RetainedPaths.supported
