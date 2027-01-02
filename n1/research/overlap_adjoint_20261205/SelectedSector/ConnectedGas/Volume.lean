import ConnectedGas.Weights
import RetainedPaths.ProductPrice

/-! Unrestricted exponential on a fixed finite volume, including the empty order. This estimate is used only for absolute rearrangement. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators


variable {I : Type} {M : ℝ} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : Summable p ∧ (∑' i, p i) ≤ M)

abbrev series (I : Type) := Σ n : ℕ, Fin n → I

include hp mass in
theorem order_volume (n : ℕ) :
    Summable (fun u : Fin n → I => price p u) ∧
      (∑' u : Fin n → I, price p u) ≤ M^n / (n.factorial:ℝ) := by
  have bd (v : Finset (Fin n → I)) :
      ∑ u ∈ v, price p u ≤ M^n / (n.factorial:ℝ) := by
    unfold price
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (RetainedPaths.product_bound (fun _ : Fin n => p) (fun _ => hp) (fun _ => mass) v)
      (Nat.cast_nonneg _)
  exact ⟨summable_of_sum_le (price_nn p hp) bd,Real.tsum_le_of_sum_le (price_nn p hp) bd⟩

include hp mass in
theorem volume :
    let f := fun t : series I => price p t.2
    Summable f ∧ (∑' t, f t) ≤ Real.exp M := by
  intro f
  have nn (t) : 0 ≤ f t := price_nn p hp _
  have ord := order_volume p hp mass
  have e : HasSum (fun n : ℕ => M^n / (n.factorial:ℝ)) (Real.exp M) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp M
  have s := Summable.of_nonneg_of_le
    (fun n => tsum_nonneg (fun u => nn ⟨n,u⟩)) (fun n => (ord n).2) e.summable
  have sm := (summable_sigma_of_nonneg nn).mpr ⟨fun n => (ord n).1,s⟩
  exact ⟨sm,sm.tsum_sigma.trans_le
    ((s.tsum_le_tsum (fun n => (ord n).2) e.summable).trans_eq e.tsum_eq)⟩

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.series
#print axioms XuGap.ConnectedGas.order_volume
#print axioms XuGap.ConnectedGas.volume
