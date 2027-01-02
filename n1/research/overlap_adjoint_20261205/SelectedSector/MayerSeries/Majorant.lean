import GaussianProjection.Actual

/-! Absolute sum over all finite distinct selections, including the empty set. The quantitative total follows from the finite powerset identity. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open MeasureTheory
open scoped ENNReal
variable {X : Type} {b : X → ℝ}

theorem finite (hb : ∀ x, 0 ≤ b x) (s : Summable b) (v : Finset (Finset X)) :
    (∑ t ∈ v, ∏ i ∈ t, b i) ≤ Real.exp (∑' i, b i) := by
  classical
  let u := v.biUnion id
  have sub : v ⊆ u.powerset := by
    intro t ht
    exact Finset.mem_powerset.mpr fun i hi => Finset.mem_biUnion.mpr ⟨t,ht,hi⟩
  calc
    _ ≤ ∑ t ∈ u.powerset, ∏ i ∈ t, b i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Finset.prod_nonneg fun i _ => hb i
    _ = ∏ i ∈ u, (b i + 1) := (Finset.prod_add_one u).symm
    _ ≤ ∏ i ∈ u, Real.exp (b i) := Finset.prod_le_prod
      (fun i _ => add_nonneg (hb i) zero_le_one) (fun i _ => Real.add_one_le_exp (b i))
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (s.sum_le_tsum _ (fun i _ => hb i))

theorem subsets (hb : ∀ x, 0 ≤ b x) (s : Summable b) :
    Summable (fun t : Finset X => ∏ i ∈ t, b i) ∧
      (∑' t : Finset X, ∏ i ∈ t, b i) ≤ Real.exp (∑' i, b i) := by
  have a := summable_of_sum_le (fun t => Finset.prod_nonneg fun i _ => hb i) (finite hb s)
  exact ⟨a,a.tsum_le_of_sum_le (finite hb s)⟩

theorem products {f : X → ℂ} (s : Summable f) :
    Summable (fun t : Finset X => ∏ i ∈ t, f i) :=
  (subsets (fun i => norm_nonneg (f i)) s.norm).1.of_norm_bounded (fun t => (norm_prod t f).le)

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.finite
#print axioms XuGap.MayerSeries.subsets
#print axioms XuGap.MayerSeries.products
