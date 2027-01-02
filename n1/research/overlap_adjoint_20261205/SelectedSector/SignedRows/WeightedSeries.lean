import SignedRows.WeightSum
import SignedRows.RoutedSeries

/-! A path series for the inverse of the compressed defect under the two weighted sums, allowing larger unweighted sums. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {α q d : ℝ}
  {l : I → ℝ} {r : J → ℝ} {E : Paths Ω α J J}
  (h : weighted E.price r r q) (lt : q < 1)

include h in
theorem power_cost (k : ℕ) : weighted (E.power k).price r r (q^k) := by
  induction k with
  | zero => rw [Paths.power, Paths.unit_price,pow_zero]; exact weighted.unit h.lhs
  | succ k ih => rw [Paths.power, Paths.mul_price,pow_succ']; exact h.product ih

include h lt in
theorem power_summable (i j : J) : Summable (fun k => (E.power k).price i j) :=
  weighted.summable (hasSum_geometric_of_lt_one h.pos lt).summable (power_cost h) i j

def seriesPaths (h : weighted E.price r r q) (lt : q < 1) : Paths Ω α J J :=
  ⟨fun i j => Entry.collect (fun k => (E.power k).get i j)
    (power_summable h lt i j)⟩

theorem series_price (i j : J) :
    (seriesPaths h lt).price i j = ∑' k, (E.power k).price i j :=
  Entry.collect_total _ (power_summable h lt i j)

theorem series_cost : weighted (seriesPaths h lt).price r r (1-q)⁻¹ := by
  have s := hasSum_geometric_of_lt_one h.pos lt
  have w := weighted.series s.summable (power_cost h)
  rw [s.tsum_eq] at w
  have e : (seriesPaths h lt).price = fun i j => ∑' k, (E.power k).price i j :=
    Matrix.ext (series_price h lt)
  rw [e]
  exact w

open ActualFiniteSU2OverlapU01
theorem series_routes {m : ℕ} [NeZero m] {U : Ω → Config m} {X : J → Site m}
    (u : routes U X X E) : routes U X X (seriesPaths h lt) :=
  fun i j => routed.collect (fun k => u.power k i j) (power_summable h lt i j)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.power_cost
#print axioms XuGap.SignedRows.power_summable
#print axioms XuGap.SignedRows.seriesPaths
#print axioms XuGap.SignedRows.series_price
#print axioms XuGap.SignedRows.series_cost
#print axioms XuGap.SignedRows.series_routes
