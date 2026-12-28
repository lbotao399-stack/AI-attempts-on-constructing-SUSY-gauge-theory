import XuGap.ActualComplexLittleBound
noncomputable section
open MeasureTheory Set Filter Topology Complex intervalIntegral Metric
open scoped Interval Real
namespace XuGap
theorem actualRectPrimitive_deriv (f : ℂ → ℂ) (a b : ℝ)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0)
    {z : ℂ} (hz : z∈actualOpenStrip a b) :
    HasDerivAt (actualRectPrimitive f) (actualZeroExtension f z) z := by
  let F := actualZeroExtension f
  let G := actualRectPrimitive f
  let O := actualOpenStrip a b
  have hO : IsOpen O := actualOpenStrip_open a b
  have hcont : ContinuousOn F O := actualZeroExtension_cont f a b hc hzero
  have hcz : ContinuousAt F z := (hcont z hz).continuousAt (hO.mem_nhds hz)
  have hder : HasDerivAt (fun u : ℂ => G (z+u)) (F z) 0 := by
    apply actualComplexDerivative_littleBound
    intro ε hε
    obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.1 hcz (ε/2) (by positivity)
    have hn : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ < δ/2 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa : ‖(0:ℂ)‖<δ/2))
    have hW : ∀ᶠ u : ℂ in 𝓝 0, z+u∈O :=
      (continuous_const.add continuous_id).continuousAt.eventually (by simpa using hO.mem_nhds hz)
    filter_upwards [hn,hW] with u hu hw
    let w := z+u
    have hw0 : w∈O := hw
    have hz' : a<z.re ∧ z.re<b := hz
    have hw' : a<w.re ∧ w.re<b := hw0
    have hdx : |w.re-z.re|≤‖u‖ := by
      have h := Complex.abs_re_le_norm (w-z)
      simpa [w,Complex.sub_re,add_sub_cancel_left] using h
    have hdy : |w.im-z.im|≤‖u‖ := by
      have h := Complex.abs_im_le_norm (w-z)
      simpa [w,Complex.sub_im,add_sub_cancel_left] using h
    have hHoriz (t : ℝ) (ht : t∈uIcc z.re w.re) :
        ‖F ((t:ℂ)+z.im*Complex.I)-F z‖≤ε/2 := by
      have ht1 := abs_sub_left_of_mem_uIcc ht
      have hdist : dist ((t:ℂ)+z.im*Complex.I) z<δ := by
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
          sub_zero,zero_add,add_zero,sub_self,abs_zero]
        linarith [ht1.trans hdx]
      exact (by simpa [dist_eq_norm] using (hsmall hdist).le)
    have hVert (t : ℝ) (ht : t∈uIcc z.im w.im) :
        ‖F ((w.re:ℂ)+t*Complex.I)-F z‖≤ε/2 := by
      have ht1 := abs_sub_left_of_mem_uIcc ht
      have hdist : dist ((w.re:ℂ)+t*Complex.I) z<δ := by
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
          sub_zero,zero_add,add_zero]
        linarith [ht1.trans hdy]
      exact (by simpa [dist_eq_norm] using (hsmall hdist).le)
    have hhc : ContinuousOn (fun t : ℝ => F ((t:ℂ)+z.im*Complex.I)) (uIcc z.re w.re) :=
      hcont.comp (by fun_prop) (fun t ht => by
        change t∈uIcc z.re w.re at ht
        rw [uIcc] at ht
        change a<((t:ℂ)+z.im*Complex.I).re ∧ ((t:ℂ)+z.im*Complex.I).re<b
        simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
          Complex.I_im,mul_zero,mul_one,sub_self,add_zero]
        exact ⟨(lt_min hz'.1 hw'.1).trans_le ht.1,ht.2.trans_lt (max_lt hz'.2 hw'.2)⟩)
    have hvc : Continuous (fun t : ℝ => F ((w.re:ℂ)+t*Complex.I)) :=
      hcont.comp_continuous (by fun_prop) (fun t => by
        change a<((w.re:ℂ)+t*Complex.I).re ∧ ((w.re:ℂ)+t*Complex.I).re<b
        simpa using hw')
    have hInc := actualRectPrimitive_increment f a b hc hd hzero hz hw0
    have hEq : G w-G z-u • F z =
      (∫ t : ℝ in z.re..w.re, (F ((t:ℂ)+z.im*Complex.I)-F z))+
        Complex.I • (∫ t : ℝ in z.im..w.im, (F ((w.re:ℂ)+t*Complex.I)-F z)) := by
      rw [intervalIntegral.integral_sub hhc.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_sub (hvc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const,intervalIntegral.integral_const,smul_sub]
      change actualRectPrimitive f w-actualRectPrimitive f z-u • F z = _
      rw [hInc]
      have hwz : u=(w.re-z.re:ℝ)+(w.im-z.im:ℝ)*Complex.I := by
        apply Complex.ext <;> simp [w,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      rw [hwz]
      simp only [smul_eq_mul,Complex.real_smul]
      push_cast
      ring
    have hb1 : ‖∫ t : ℝ in z.re..w.re, (F ((t:ℂ)+z.im*Complex.I)-F z)‖≤(ε/2)*|w.re-z.re| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hHoriz t (uIoc_subset_uIcc ht))
    have hb2 : ‖∫ t : ℝ in z.im..w.im, (F ((w.re:ℂ)+t*Complex.I)-F z)‖≤(ε/2)*|w.im-z.im| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hVert t (uIoc_subset_uIcc ht))
    change ‖G w-G (z+0)-u • F z‖≤_
    rw [add_zero,hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    calc
      _ ≤ (ε/2)*|w.re-z.re|+(ε/2)*|w.im-z.im| := add_le_add hb1 hb2
      _ ≤ ε*‖u‖ := by nlinarith [mul_le_mul_of_nonneg_left hdx (by linarith : 0≤ε/2),
        mul_le_mul_of_nonneg_left hdy (by linarith : 0≤ε/2)]
  have hder' : HasDerivAt (fun u : ℂ => G (z+u)) (F z) (z-z) := by simpa using hder
  refine (hder'.comp_sub_const z z).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  change G u=G (z+(u-z))
  rw [show z+(u-z)=u by ring]
#print axioms XuGap.actualRectPrimitive_deriv
end XuGap
