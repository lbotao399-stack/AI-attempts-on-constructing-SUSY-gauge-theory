import XuGap.OriginalU05RatioShiftLimit851
open Set MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05RatioPositiveInduction851
    (r g : ℕ → ℕ → ℝ → ℝ) (A B : ℝ) (hAB : A < B)
    (k : ℕ) (hk : 0 < k)
    (hC : ∀ i l x, x ∈ Icc A B → ContinuousAt (r i l) x)
    (hN : ∀ i l, (∃ x ∈ Icc A B, 0 < r i l x) →
      ∃ bad : Set ℝ, bad.Finite ∧
      ∀ x ∈ Icc A B, x ∉ bad →
        0 < r i l x ∧ HasDerivAt (fun y => Real.log (r i l y)) (g i l x) x)
    (hI : ∀ i l, IntervalIntegrable (g i l) volume A B)
    (hBase : ∀ i < k, ∀ l, ∃ x ∈ Icc A B, 0 < r i l x)
    (hShift : ∀ i l, k ≤ i → ∃ x y,
      x ∈ Icc A B ∧ y ∈ Icc A B ∧ r i l x = r (i-k) (l+1) y) :
    ∀ i l x, x ∈ Icc A B → 0 < r i l x := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro l
    have hW : ∃ x ∈ Icc A B, 0 < r i l x := by
      by_cases hi : i < k
      · exact hBase i hi l
      · obtain ⟨x,y,hx,hy,heq⟩ := hShift i l (le_of_not_gt hi)
        refine ⟨x,hx,?_⟩
        rw [heq]
        exact ih (i-k) (by omega) (l+1) y hy
    obtain ⟨bad,hbad,hgood⟩ := hN i l hW
    exact originalU05LogFiniteExceptions851 (r i l) (g i l) A B hAB bad hbad (hC i l)
      (fun x hx hn => (hgood x hx hn).1) (fun x hx hn => (hgood x hx hn).2) (hI i l)
#print axioms originalU05RatioPositiveInduction851
end XuGap.NativeSchwartz
