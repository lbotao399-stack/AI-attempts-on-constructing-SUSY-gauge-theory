import RetainedPaths.IndexSum

/-! Uniform finite partial sums. Every charge is paid at the same field as the input coefficient. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω K Y I : Type} {α s q h χ B R B₀ : ℝ} {n : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (n i) ↪ K) (k : ℕ)

omit [Fintype K] in
theorem itemWeight_ge (ha : 0 ≤ α) (hc : 0 ≤ χ) (u : indices A C key k h χ) :
    1 ≤ itemWeight A C key k u := penalty_ge _ _ _ _ ha hc _

omit [Fintype K] in
theorem item_measurable [MeasurableSpace Ω] (ha : 0 ≤ α)
    (o : pathMeasurable A) (p : pathMeasurable C) {a : Ω → I → ℂ}
    (ma : ∀ i, Measurable fun x => a x i) (u : indices A C key k h χ) (y : Finset Y) :
    Measurable (item A C key k a u y) :=
  (ma u.1).mul (measured_coefficient A C (key u.1) k ha o p u.2 y)

variable (ha : 0 ≤ α) (hc : 0 ≤ χ) (pr : 0 < R)
    (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B) (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (o : A.cap (s/R^3)) (p : C.cap (B*R^2)) (b : squareRows C.price q)
variable {a : Ω → I → ℂ}
    (pay : ∀ x (v : Finset I), ∑ i ∈ v, ‖a x i‖ * (widthCost s q χ B / R^3)^(n i) ≤ B₀)

include ha hc pr cap hs hb cut o p b pay in
theorem items_bound (x : Ω) (v : Finset (indices A C key k h χ)) :
    (∑ u ∈ v, ∑ y, itemWeight A C key k u * ‖item A C key k a u y x‖) ≤ B₀ := by
  obtain ⟨sm,cost⟩ := index_sum A C key k ha hc pr cap hs hb cut o p b
    (fun i => ‖a x i‖) (fun _ => norm_nonneg _) (pay x)
  refine (Finset.sum_le_sum ?_).trans ((sm.sum_le_tsum v (fun u _ =>
    mul_nonneg (norm_nonneg _) (paidCost_nonneg _ _ _ _ ha hc _))).trans cost)
  intro u _
  simp only [item, norm_mul, mul_left_comm (itemWeight A C key k u)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (paidCost_ge A C (key u.1) k ha
    ((pow_pos pr 3).trans_le cap) hc o b u.2 (fun _ => x)) (norm_nonneg _)

include ha hc pr cap hs hb cut o p b pay in
theorem items_plain (x : Ω) (v : Finset (indices A C key k h χ)) :
    (∑ u ∈ v, ∑ y, ‖item A C key k a u y x‖) ≤ B₀ :=
  (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun _ _ =>
    le_mul_of_one_le_left (norm_nonneg _) (itemWeight_ge _ _ _ _ ha hc u)).trans
      (items_bound A C key k ha hc pr cap hs hb cut o p b pay x v)

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.itemWeight_ge
#print axioms XuGap.RetainedPaths.item_measurable
#print axioms XuGap.RetainedPaths.items_bound
#print axioms XuGap.RetainedPaths.items_plain
