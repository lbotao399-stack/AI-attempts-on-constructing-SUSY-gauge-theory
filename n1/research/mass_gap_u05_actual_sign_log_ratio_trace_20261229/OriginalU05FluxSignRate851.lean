import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05FluxSignRate851 (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε) :
    let s := R ^ (-(4/5:ℝ))
    0 < s ∧ s ≤ 1 ∧
    R^(-2:ℝ) * s^(-2-ε) ≤ R^(-(2/5:ℝ)+ε) ∧
    R^(2:ℝ) * s^(3:ℝ) ≤ R^(-(2/5:ℝ)+ε) := by
  dsimp
  have hp : 0 < R := by linarith
  refine ⟨Real.rpow_pos_of_pos hp _,?_,?_,?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  · rw [←Real.rpow_mul hp.le,←Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hR
    nlinarith
  · rw [←Real.rpow_mul hp.le,←Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
theorem originalU05FluxSignLimit851 (m C ε : ℝ) (hε : ε < 2/5)
    (hflux : ∀ R : ℝ, 1 ≤ R → 0 ≤ -2*m + C*R^(-(2/5:ℝ)+ε)) :
    m ≤ 0 := by
  have hlim : Tendsto (fun R : ℝ => R^(-(2/5:ℝ)+ε)) atTop (𝓝 0) := by
    rw [show -(2/5:ℝ)+ε = -(2/5-ε) by ring]; exact tendsto_rpow_neg_atTop (y := 2/5-ε) (by linarith)
  have hb : Tendsto (fun R : ℝ => -2*m + C*R^(-(2/5:ℝ)+ε)) atTop (𝓝 (-2*m)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hlim.const_mul C)
  have hn : ∀ᶠ R : ℝ in atTop, 0 ≤ -2*m + C*R^(-(2/5:ℝ)+ε) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact hflux R hR
  have hn' := ge_of_tendsto (x := (atTop : Filter ℝ)) hb hn
  linarith
#print axioms originalU05FluxSignRate851
#print axioms originalU05FluxSignLimit851
end XuGap.NativeSchwartz
