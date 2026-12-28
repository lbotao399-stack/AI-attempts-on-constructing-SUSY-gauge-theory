import XuGap.ActualZeroExtension
noncomputable section
open MeasureTheory Set Filter Topology Complex intervalIntegral Metric
open scoped Interval Real
namespace XuGap
def actualRectPrimitive (f : ℂ → ℂ) (z : ℂ) :=
  Complex.I • (∫ t : ℝ in (0:ℝ)..z.im, actualZeroExtension f ((z.re:ℂ)+t*Complex.I))

theorem actualRectPrimitive_horizontal (f : ℂ → ℂ) (a b : ℝ)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0)
    {x x' y : ℝ} (hx : a<x) (hxb : x<b) (hx' : a<x') (hxb' : x'<b) :
    actualRectPrimitive f ⟨x',y⟩-actualRectPrimitive f ⟨x,y⟩ =
      ∫ t : ℝ in x..x', actualZeroExtension f ((t:ℂ)+y*Complex.I) := by
  by_cases hy : 0 ≤ y
  · have hv (s : ℝ) : (∫ t : ℝ in (0:ℝ)..y, actualZeroExtension f ((s:ℂ)+t*Complex.I)) =
        ∫ t : ℝ in (0:ℝ)..y, f ((s:ℂ)+t*Complex.I) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hy] at ht
      simp [actualZeroExtension,Complex.add_im,Complex.mul_im,ht.1]
    have hh : (∫ t : ℝ in x..x', actualZeroExtension f ((t:ℂ)+y*Complex.I)) =
        ∫ t : ℝ in x..x', f ((t:ℂ)+y*Complex.I) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp [actualZeroExtension,Complex.add_im,Complex.mul_im,hy]
    simp only [actualRectPrimitive,hh,hv]
    exact actualBoundaryRectangle f a b hc hd hzero hx hxb hx' hxb' hy
  · have hv (s : ℝ) (hs : a<s) (hs' : s<b) :
        (∫ t : ℝ in (0:ℝ)..y, actualZeroExtension f ((s:ℂ)+t*Complex.I))=0 := by
      refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) ?_).trans intervalIntegral.integral_zero
      intro t ht
      rw [uIcc_of_ge (le_of_lt (lt_of_not_ge hy))] at ht
      by_cases hz : 0≤t
      · have ht0 : t=0 := le_antisymm ht.2 hz
        simp [actualZeroExtension,ht0,hzero s hs hs']
      · simp [actualZeroExtension,Complex.add_im,Complex.mul_im,hz]
    have hh : (∫ t : ℝ in x..x', actualZeroExtension f ((t:ℂ)+y*Complex.I))=0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro t ht
      simp [actualZeroExtension,Complex.add_im,Complex.mul_im,hy]
    simp [actualRectPrimitive,hv x hx hxb,hv x' hx' hxb',hh]

#print axioms XuGap.actualRectPrimitive_horizontal
end XuGap
