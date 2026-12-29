import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05ThinRate851 (D C ε : ℝ)
    (hε : ε < (1:ℝ)/5)
    (h : ∀ᶠ R : ℝ in atTop,
      |D| ≤ C*(R ^ (-(1:ℝ)/10+ε/2) + R ^ (-(1:ℝ)))) :
    D = 0 := by
  have h1 : Tendsto (fun R : ℝ => R ^ (-(1:ℝ)/10+ε/2)) atTop (𝓝 0) :=
    by convert tendsto_rpow_neg_atTop (y:=(1:ℝ)/10-ε/2) (by linarith) using 1; ring
  have h2 : Tendsto (fun R : ℝ => R ^ (-(1:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hC : Tendsto (fun _ : ℝ => C) atTop (𝓝 C) := tendsto_const_nhds
  have h3 := hC.mul (h1.add h2)
  have hh : |D| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using h3) h
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
#print axioms originalU05ThinRate851
end XuGap.NativeSchwartz
