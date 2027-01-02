import KernelJets.Moment
import Guarded.SubsetSum
import InteriorJets.OneFiber

/-! Charge the whole signed differentiated contribution on each set of fresh representatives. The same polynomial moment pays every derivative placement. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open scoped ENNReal ContDiff
variable {γ ι J χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
    [Fintype χ] {chart : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc a R : ℝ} [DecidableEq J] (coord : J × χ ↪ ι) (old U : Finset J)
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R 1 0 (Guarded.embed coord old) d x ratio (fun _ => 1) chart)
open Guarded InteriorJets
variable {Out T : Type} [Fintype Out] {n : ℕ} (g : Fin n → Record T J)
    (f : picks g → Out → chart → ℂ) (dom : MeasurableSet chart)
    (mf : ∀ p y, Measurable (f p y)) {B : ℝ} {m : ℕ} (nn : 0 ≤ B)
    (bd : ∀ z, ∑ p, ∑ y, ‖f p y z‖ ≤ B*(∏ i, ratioPrice d x i z.val)*energy z.val^m)
    (ev : ∀ p y z, f p y z ≠ 0 → ∀ j ∈ edges g p, large coord R z.val j)

include data dom mf nn bd ev in
theorem fiber_estimate :
    (∑ p ∈ fiber g old U, ∑ y,
      ∫⁻ z, ENNReal.ofReal ‖originalJoinedDensity944 Q β z * clipped chart (f p) y z‖) ≤
      integralPrice β Kc Dc a R 1 m (embed coord (old ∪ U)) x B := by
  let s := fiber g old U
  let h := fun (q : ↥s × Out) => f q.1.val q.2
  have price (z : chart) :
      ∑ q, ‖h q z‖ ≤ B*(∏ i, ratioPrice d x i z.val)*energy z.val^m := by
    rw [Fintype.sum_prod_type]
    change ∑ i ∈ s.attach, ∑ y, ‖f i.val y z‖ ≤ _
    rw [Finset.sum_attach s (fun i => ∑ y, ‖f i y z‖)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (bd z)
  have support (q : ↥s × Out) (z : chart) (nz : h q z ≠ 0) :
      z.val ∈ domain coord U R chart := by
    have he : fresh g old q.1.val = U := (Finset.mem_filter.mp q.1.property).2
    refine ⟨z.property,?_⟩
    rw [← he]
    exact fun j hj => ev q.1.val q.2 z nz j (Finset.mem_sdiff.mp hj).1
  have v := weighted (narrow coord old U R data) h dom
    (fun q => mf q.1.val q.2) nn price (fun _ h => h.1) support
  rw [Fintype.sum_prod_type] at v
  rw [← Finset.sum_attach s (fun i => ∑ y, ∫⁻ z, ENNReal.ofReal
    ‖originalJoinedDensity944 Q β z * clipped chart (f i) y z‖)]
  exact v

include data dom mf nn bd ev in
theorem fresh_estimate (μ : ℝ) :
    (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh g old p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖originalJoinedDensity944 Q β z * clipped chart (f p) y z‖) ≤
      ENNReal.ofReal (Real.exp (factor (Fintype.card χ) Kc a R μ * (guards g \ old).card)) *
        integralPrice β Kc Dc a R 1 m (embed coord old) x B := by
  refine grouped_price (Real.exp_nonneg _) g old μ _ _ fun U sep => ?_
  have e := fiber_estimate coord old U data g f dom mf nn bd ev
  exact (mul_le_mul_right e _).trans_eq (marked_price coord old U β Kc Dc a R 1 m x B μ sep)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.fiber_estimate
#print axioms XuGap.KernelJets.fresh_estimate
