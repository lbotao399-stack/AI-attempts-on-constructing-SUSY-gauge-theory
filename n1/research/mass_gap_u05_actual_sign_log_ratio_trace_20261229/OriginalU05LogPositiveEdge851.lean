import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05LogPositiveEdge851 (r g : ℝ → ℝ) (a b C : ℝ)
    (hab : a < b) (hV : ContinuousAt r b)
    (hr : ∀ x ∈ Ico a b, 0 < r x)
    (hc : ∀ x ∈ Ico a b, ContinuousAt r x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt (fun y => Real.log (r y)) (g x) x)
    (hi : ∀ x ∈ Ico a b, IntervalIntegrable g volume a x)
    (hL1 : ∀ x ∈ Ico a b, |∫ y in a..x, g y| ≤ C) :
    0 < r b := by
  have H (x : ℝ) (hx : x ∈ Ico a b) : Real.exp (Real.log (r a)-C) ≤ r x := by
    have hcont : ContinuousOn (fun y => Real.log (r y)) (Icc a x) := by
      intro y hy
      have hyy : y ∈ Ico a b := ⟨hy.1,hy.2.trans_lt hx.2⟩
      exact ((Real.continuousAt_log (hr y hyy).ne').comp (hc y hyy)).continuousWithinAt
    have hd' : ∀ y ∈ Ioo a x, HasDerivAt (fun y => Real.log (r y)) (g y) y :=
      fun y hy => hd y ⟨hy.1,hy.2.trans hx.2⟩
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont hd' (hi x hx)
    have hbnd := (neg_le_abs (∫ y in a..x, g y)).trans (hL1 x hx)
    have hh : Real.log (r a)-C ≤ Real.log (r x) := by linarith
    exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (hr x hx))
  have ht : Tendsto r (𝓝[<] b) (𝓝 (r b)) := hV.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ x in 𝓝[<] b, Real.exp (Real.log (r a)-C) ≤ r x := by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact H x ⟨hx.1.le,hx.2⟩
  exact (Real.exp_pos _).trans_le (ge_of_tendsto ht he)
#print axioms originalU05LogPositiveEdge851
end XuGap.NativeSchwartz
