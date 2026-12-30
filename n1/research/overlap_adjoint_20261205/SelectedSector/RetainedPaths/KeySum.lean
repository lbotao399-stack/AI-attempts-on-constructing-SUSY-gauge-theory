import RetainedPaths.KeyCost

/-! The fixed countable series has a uniform bound at the physical width, also after choosing a different field at each exterior coefficient. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω K Y : Type} {α s q h χ B R : ℝ} {n : ℕ} [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : Fin n ↪ K) (k : ℕ)

theorem paidCost_ge (ha : 0 ≤ α) (hh : 0 < h) (hc : 0 ≤ χ)
    (o : A.cap s) (b : squareRows C.price q) (t : picks A C key k h χ) (x : Finset Y → Ω) :
    (∑ y, penalty A C key k t * ‖coefficient A C key k t y (x y)‖) ≤ paidCost A C key k t := by
  exact Finset.sum_le_sum fun y _ => envelope_ge (restrictOpen A key) (restrictPair C key)
    k ha hh hc (fun i => o (key i)) (restrict_square C key b) _ _ _

omit [Fintype K] in
theorem measured_coefficient [MeasurableSpace Ω] (ha : 0 ≤ α) (o : pathMeasurable A)
    (p : pathMeasurable C) (t : picks A C key k h χ) (y : Finset Y) :
    Measurable (coefficient A C key k t y) :=
  observed (restrictOpen A key) (restrictPair C key) k ha (fun i => o (key i))
    (fun i j => p (key i) (key j)) t.val h y

variable (ha : 0 ≤ α) (hc : 0 ≤ χ) (pr : 0 < R)
    (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B) (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (o : A.cap (s/R^3)) (p : C.cap (B*R^2)) (b : squareRows C.price q)

include ha hc pr cap hs hb cut o p b in
theorem key_sum :
    Summable (fun t : picks A C key k h χ => paidCost A C key k t) ∧
    (∑' t : picks A C key k h χ, paidCost A C key k t) ≤ (widthCost s q χ B / R^3)^n := by
  have u := physical_width (restrictOpen A key) (restrictPair C key) k ha hc pr cap hs hb cut
    (fun i => o (key i)) (restrict_cap C key p) (restrict_square C key b)
  refine ⟨u.1.subtype _, (Summable.tsum_subtype_le _ _ ?_ u.1).trans u.2⟩
  exact fun _ => Finset.sum_nonneg fun _ _ => envelope_nonneg _ _ _ ha hc h _ _

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.paidCost_ge
#print axioms XuGap.RetainedPaths.measured_coefficient
#print axioms XuGap.RetainedPaths.key_sum
