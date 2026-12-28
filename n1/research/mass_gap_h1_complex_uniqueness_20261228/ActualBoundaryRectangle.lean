import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
noncomputable section
open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Interval Real
namespace XuGap
theorem actualBoundaryRectangle (f : ℂ → ℂ) (a b : ℝ)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0)
    {x x' y : ℝ} (hx : a<x) (hxb : x<b) (hx' : a<x') (hxb' : x'<b) (hy : 0 ≤ y) :
    Complex.I • (∫ t : ℝ in (0:ℝ)..y, f ((x':ℂ)+t*Complex.I)) -
      Complex.I • (∫ t : ℝ in (0:ℝ)..y, f ((x:ℂ)+t*Complex.I)) =
      ∫ t : ℝ in x..x', f ((t:ℂ)+y*Complex.I) := by
  have h1 : ContinuousOn f ([[x,x']] ×ℂ [[(0:ℝ),y]]) := hc.mono (by
    intro z hz
    have hz' := (mem_reProdIm.mp hz).2
    rw [uIcc_of_le hy] at hz'
    exact hz'.1)
  have h2 : DifferentiableOn ℂ f (Ioo (min x x') (max x x') ×ℂ Ioo (min 0 y) (max 0 y)) :=
    hd.mono (by
      intro z hz
      have hz' := (mem_reProdIm.mp hz).2
      rw [min_eq_left hy] at hz'
      exact hz'.1)
  have h3 := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f (⟨x,0⟩:ℂ) (⟨x',y⟩:ℂ) h1 h2
  have hbot : (∫ t : ℝ in x..x', f (t:ℂ))=0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc] at ht
    exact hzero t (lt_of_lt_of_le (lt_min hx hx') ht.1)
      (lt_of_le_of_lt ht.2 (max_lt hxb hxb'))
  change (∫ t : ℝ in x..x', f ((t:ℂ)+((0:ℝ):ℂ)*Complex.I)) -
      (∫ t : ℝ in x..x', f ((t:ℂ)+y*Complex.I))+
      Complex.I • (∫ t : ℝ in (0:ℝ)..y, f ((x':ℂ)+t*Complex.I))-
      Complex.I • (∫ t : ℝ in (0:ℝ)..y, f ((x:ℂ)+t*Complex.I)) =0 at h3
  simp only [Complex.ofReal_zero,zero_mul,add_zero,hbot,zero_sub] at h3
  linear_combination h3
#print axioms XuGap.actualBoundaryRectangle
end XuGap
