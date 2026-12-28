import XuGap.ActualRectPrimitive
noncomputable section
open MeasureTheory Set Filter Topology Complex intervalIntegral Metric
open scoped Interval Real
namespace XuGap
theorem actualRectPrimitive_increment (f : ℂ → ℂ) (a b : ℝ)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0)
    {z w : ℂ} (hz : z∈actualOpenStrip a b) (hw : w∈actualOpenStrip a b) :
    actualRectPrimitive f w-actualRectPrimitive f z =
      (∫ t : ℝ in z.re..w.re, actualZeroExtension f ((t:ℂ)+z.im*Complex.I))+
      Complex.I • (∫ t : ℝ in z.im..w.im, actualZeroExtension f ((w.re:ℂ)+t*Complex.I)) := by
  let q : ℂ := ⟨w.re,z.im⟩
  have hz' : a<z.re ∧ z.re<b := hz
  have hw' : a<w.re ∧ w.re<b := hw
  have hh := actualRectPrimitive_horizontal f a b hc hd hzero hz'.1 hz'.2 hw'.1 hw'.2 (y:=z.im)
  have hVert : actualRectPrimitive f w-actualRectPrimitive f q =
      Complex.I • (∫ t : ℝ in z.im..w.im, actualZeroExtension f ((w.re:ℂ)+t*Complex.I)) := by
    have hcont : Continuous (fun t : ℝ => actualZeroExtension f ((w.re:ℂ)+t*Complex.I)) :=
      (actualZeroExtension_cont f a b hc hzero).comp_continuous (by fun_prop)
        (fun t => by change a<((w.re:ℂ)+t*Complex.I).re ∧ ((w.re:ℂ)+t*Complex.I).re<b; simpa)
    change Complex.I • (∫ t : ℝ in (0:ℝ)..w.im, actualZeroExtension f ((w.re:ℂ)+t*Complex.I)) -
      Complex.I • (∫ t : ℝ in (0:ℝ)..z.im, actualZeroExtension f ((w.re:ℂ)+t*Complex.I)) = _
    rw [← smul_sub,← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    congr 1
    abel
  have heq : z=(⟨z.re,z.im⟩:ℂ) := by apply Complex.ext <;> rfl
  rw [← heq] at hh
  change actualRectPrimitive f q-actualRectPrimitive f z = _ at hh
  calc
    _ = (actualRectPrimitive f q-actualRectPrimitive f z)+(actualRectPrimitive f w-actualRectPrimitive f q) := by abel
    _ = _ := by rw [hh,hVert]
#print axioms XuGap.actualRectPrimitive_increment
end XuGap
