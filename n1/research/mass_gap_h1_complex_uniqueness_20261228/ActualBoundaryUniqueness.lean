import XuGap.ActualRectDerivative
noncomputable section
open Filter Topology Set Complex MeasureTheory intervalIntegral
open scoped Interval Real
namespace XuGap
theorem actualOpenStrip_convex (a b : ℝ) : Convex ℝ (actualOpenStrip a b) := by
  intro z hz w hw u v hu hv huv
  change a<z.re ∧ z.re<b at hz
  change a<w.re ∧ w.re<b at hw
  change a<(u • z+v • w).re ∧ (u • z+v • w).re<b
  simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
  by_cases h : 0<u
  · have h1 := mul_lt_mul_of_pos_left hz.1 h
    have h2 := mul_le_mul_of_nonneg_left hw.1.le hv
    have h3 := mul_lt_mul_of_pos_left hz.2 h
    have h4 := mul_le_mul_of_nonneg_left hw.2.le hv
    have hA : (u+v)*a=1*a := by rw [huv]
    have hB : (u+v)*b=1*b := by rw [huv]
    constructor <;> nlinarith
  · have hu0 : u=0 := le_antisymm (le_of_not_gt h) hu
    have hv1 : v=1 := by linarith
    simpa [hu0,hv1] using hw

theorem actualRectPrimitive_zero_below (f : ℂ → ℂ) (a b : ℝ)
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0) {z : ℂ}
    (hz : z∈actualOpenStrip a b) (hy : z.im≤0) : actualRectPrimitive f z=0 := by
  have hz' : a<z.re ∧ z.re<b := hz
  have hh : (∫ t : ℝ in (0:ℝ)..z.im, actualZeroExtension f ((z.re:ℂ)+t*Complex.I))=0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) ?_).trans intervalIntegral.integral_zero
    intro t ht
    rw [uIcc_of_ge hy] at ht
    by_cases hp : 0≤t
    · have ht0 : t=0 := le_antisymm ht.2 hp
      simp [actualZeroExtension,ht0,hzero z.re hz'.1 hz'.2]
    · simp [actualZeroExtension,Complex.add_im,Complex.mul_im,hp]
  simp [actualRectPrimitive,hh]

theorem actualBoundaryUniqueness_strict (f : ℂ → ℂ) (a b : ℝ) (hab : a<b)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0) :
    EqOn f 0 {z : ℂ | 0 < z.im} := by
  let O := actualOpenStrip a b
  let J := actualRectPrimitive f
  have hOpen : IsOpen O := actualOpenStrip_open a b
  have hDiff : DifferentiableOn ℂ J O := fun z hz =>
    (actualRectPrimitive_deriv f a b hc hd hzero hz).differentiableAt.differentiableWithinAt
  let z₀ : ℂ := ⟨(a+b)/2,-1⟩
  have hz0 : z₀∈O := by change a<(a+b)/2 ∧ (a+b)/2<b; constructor <;> linarith
  have hJ : EqOn J 0 O := by
    apply (hDiff.analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const)
      (actualOpenStrip_convex a b).isPreconnected hz0
    filter_upwards [hOpen.mem_nhds hz0,isOpen_lt Complex.continuous_im continuous_const |>.mem_nhds
      (show z₀.im<0 by change (-1:ℝ)<0; norm_num)] with z hz hz'
    exact actualRectPrimitive_zero_below f a b hzero hz hz'.le
  have hF (z : ℂ) (hz : z∈O) (hIm : 0<z.im) : f z=0 := by
    have hJ0 : HasDerivAt J 0 z := by
      refine (hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hOpen.mem_nhds hz] with w hw
      exact hJ hw
    have h := (actualRectPrimitive_deriv f a b hc hd hzero hz).unique hJ0
    simpa [actualZeroExtension,hIm.le] using h
  let U : Set ℂ := {z | 0<z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ U := by
    intro z hz w hw u v hu hv huv
    change 0<z.im at hz
    change 0<w.im at hw
    change 0<(u • z+v • w).im
    simp only [Complex.add_im,Complex.smul_im]
    by_cases h : 0<u
    · exact add_pos_of_pos_of_nonneg (mul_pos h hz) (mul_nonneg hv hw.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu hz.le) (mul_pos (by linarith) hw)
  let q : ℂ := ⟨(a+b)/2,1⟩
  have hqO : q∈O := by change a<(a+b)/2 ∧ (a+b)/2<b; constructor <;> linarith
  have hqU : q∈U := by change (0:ℝ)<1; norm_num
  apply (hd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconv.isPreconnected hqU
  filter_upwards [hOpen.mem_nhds hqO,hU.mem_nhds hqU] with z hz hz'
  exact hF z hz hz'

#print axioms XuGap.actualOpenStrip_convex
#print axioms XuGap.actualRectPrimitive_zero_below
#print axioms XuGap.actualBoundaryUniqueness_strict

theorem actualBoundaryUniqueness_real (f : ℂ → ℂ) (a b : ℝ) (hab : a<b)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hzero : ∀ x : ℝ, a<x → x<b → f (x:ℂ)=0) (s : ℝ) : f (s:ℂ)=0 := by
  let z (n : ℕ) : ℂ := (s:ℂ)+((1+(n:ℝ))⁻¹:ℝ)*Complex.I
  have hz (n : ℕ) : 0 < (z n).im := by
    change 0 < ((s:ℂ)+((1+(n:ℝ))⁻¹:ℝ)*Complex.I).im
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero]
    positivity
  have hlim : Tendsto z atTop (𝓝 (s:ℂ)) := by
    have ht : Tendsto (fun n : ℕ => (1+(n:ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [one_div,add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [z] using tendsto_const_nhds.add (((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const Complex.I))
  have hWithin : Tendsto z atTop (𝓝[{z : ℂ | 0 ≤ z.im}] (s:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim,Eventually.of_forall fun n => (hz n).le⟩
  have hf := (hc (s:ℂ) (by simp)).tendsto.comp hWithin
  have hEq : ∀ n, f (z n)=0 := fun n => actualBoundaryUniqueness_strict f a b hab hc hd hzero (hz n)
  exact tendsto_nhds_unique hf (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hEq n).symm))
#print axioms XuGap.actualBoundaryUniqueness_real
end XuGap
