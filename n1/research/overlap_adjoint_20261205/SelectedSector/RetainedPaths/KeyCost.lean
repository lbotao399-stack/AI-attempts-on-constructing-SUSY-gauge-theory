import RetainedPaths.Observed
import RetainedPaths.ActualWidth
import SignedRows.KeyLayers

/-! Charge a fixed injective occurrence list. Only the support of the universal price is retained and it works simultaneously on the entire field chart. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω K Y : Type} {α s q h χ B R : ℝ} {n : ℕ} [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : Fin n ↪ K) (k : ℕ)

theorem restrict_cap (p : C.cap B) : (restrictPair C key).cap B := by
  intro i
  change ∑ j, C.price (key i) (key j) ≤ B
  rw [← Finset.sum_map]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => C.nonneg _ _)).trans (p (key i))

abbrev picks (h χ : ℝ) :=
  ↥(active (restrictOpen A key) (restrictPair C key) k h χ)

def coefficient (t : picks A C key k h χ) (y : Finset Y) (x : Ω) :=
  scaled (restrictOpen A key) (restrictPair C key) k h t.val x y

def paidCost (t : picks A C key k h χ) :=
  ∑ y, envelope (restrictOpen A key) (restrictPair C key) k h χ t.val y

def penalty (t : picks A C key k h χ) :=
  weight (restrictOpen A key) (restrictPair C key) k χ t.val

omit [Fintype K] in
theorem penalty_ge (ha : 0 ≤ α) (hc : 0 ≤ χ) (t : picks A C key k h χ) :
    1 ≤ penalty A C key k t := weight_ge _ _ _ ha hc t.val

omit [Fintype K] in
theorem paidCost_nonneg (ha : 0 ≤ α) (hc : 0 ≤ χ) (t : picks A C key k h χ) :
    0 ≤ paidCost A C key k t :=
  Finset.sum_nonneg fun _ _ => envelope_nonneg _ _ _ ha hc h t.val _

theorem price_countable (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (b : squareRows C.price q) :
    Countable (picks A C key k h χ) :=
  active_countable _ _ _ ha hh hc hs (fun i => o (key i)) (restrict_cap C key p)
    (restrict_square C key b)

theorem exact_word (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (b : squareRows C.price q) (x : Ω) (y : Finset Y) :
    HasSum (fun t : picks A C key k h χ => coefficient A C key k t y x)
      (wordRead (A.read x) (C.read x) key h y) :=
  (hasSum_subtype_iff_of_support_subset (supported (restrictOpen A key) (restrictPair C key)
    k ha hh hc (fun i => o (key i)) (restrict_square C key b) x y)).mpr
    (scaled_sum _ _ _ ha hh hs (fun i => o (key i)) (restrict_cap C key p)
      (restrict_square C key b) x y)

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.restrict_cap
#print axioms XuGap.RetainedPaths.picks
#print axioms XuGap.RetainedPaths.coefficient
#print axioms XuGap.RetainedPaths.paidCost
#print axioms XuGap.RetainedPaths.penalty
#print axioms XuGap.RetainedPaths.penalty_ge
#print axioms XuGap.RetainedPaths.paidCost_nonneg
#print axioms XuGap.RetainedPaths.price_countable
#print axioms XuGap.RetainedPaths.exact_word
