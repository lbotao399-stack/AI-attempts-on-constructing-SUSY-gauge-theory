import HtData
import ChVHeat

/-! Spectral concentration at the origin without a gap assumption. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open GoT GoT.Theory ChiralValues
namespace SectorHeat

theorem positive_energy {p : E4} (hp : p ∈ forwardCone) (hne : p ≠ 0) : 0 < p 0 := by
  by_contra! h
  have hz := le_antisymm h hp.1
  have sq : (∑ k : Fin 3, p k.succ ^ 2) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun k _ => sq_nonneg _)
    simpa only [hz,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hp.2
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (p k.succ))).mp sq
  apply hne
  ext i
  cases i using Fin.cases with
  | zero => exact hz
  | succ k => simpa using each k (Finset.mem_univ _)

theorem symbol_limit {p : E4} (hp : p ∈ forwardCone) :
    Tendsto (fun t => heat t p) atTop
      (𝓝 (({0} : Set E4).indicator (fun _ => (1 : ℂ)) p)) := by
  by_cases hz : p = 0
  · subst p
    simp [heat_origin]
  have h := tendsto_neg_atTop_atBot.atBot_mul_const (positive_energy hp hz)
  have r := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp h)
  simpa only [heat, max_eq_left hp.1, Function.comp_def, Complex.ofReal_zero,
    Set.indicator_of_not_mem (show p ∉ ({0} : Set E4) from hz)] using r

theorem free_limit (ν : Measure E4) [IsFiniteMeasure ν] (supp : ν forwardConeᶜ = 0) :
    Tendsto (fun t => ∫ p, heat t p ∂ν) atTop (𝓝 (ν.real {0} : ℂ)) := by
  have limit : ∀ᵐ p ∂ν, Tendsto (fun t => heat t p) atTop
      (𝓝 (({0} : Set E4).indicator (fun _ => (1 : ℂ)) p)) := by
    filter_upwards [show ∀ᵐ p ∂ν, p ∈ forwardCone from supp] with p hp
    exact symbol_limit hp
  have d := tendsto_integral_filter_of_dominated_convergence (F := heat) (μ := ν)
    (l := atTop) (f := ({0} : Set E4).indicator (fun _ => (1 : ℂ))) (fun _ => (1 : ℝ))
    ((eventually_ge_atTop 0).mono fun _ ht => (heat_bdd ht).1.aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun _ ht => ae_of_all ν (heat_le ht)) (integrable_const _) limit
  rw [integral_indicator (measurableSet_singleton _),setIntegral_const] at d
  simpa only [Complex.real_smul, mul_one] using d

#print axioms SectorHeat.positive_energy
#print axioms SectorHeat.symbol_limit
#print axioms SectorHeat.free_limit
end SectorHeat
