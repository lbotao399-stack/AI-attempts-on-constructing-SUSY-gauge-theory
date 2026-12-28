import Mathlib.Order.Filter.Finite
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.BigOperators

open Filter
open scoped BigOperators

namespace XuGap

theorem actualRadialRecombine {ι κ A W : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid W] [Module ℂ W] (f : ι → ℝ → ℂ) (c : κ → ℝ → ℂ)
    (b : ι → κ → ℂ) (G : ι → A → W)
    (h : ∀ i, ∀ᶠ t in atTop, f i t = ∑ j, b i j * c j t) :
    ∀ᶠ t in atTop, ∀ x, (∑ i, f i t • G i x) =
      ∑ j, c j t • (∑ i, b i j • G i x) := by
  classical
  filter_upwards [eventually_all.mpr h] with t ht
  intro x
  simp_rw [ht, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [mul_comm]

#print axioms XuGap.actualRadialRecombine

end XuGap
