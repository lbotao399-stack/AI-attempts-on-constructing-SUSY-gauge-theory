import Mathlib
namespace XuGap.MagneticGreen947
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Interval

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact unit-period Green identity for two spinor sections with the same
unitary magnetic transition. The imaginary connection term is kept, and
endpoint cancellation is proved using the unitary phase. -/
theorem magnetic_green_interval
    (f g f' g':ℝ→E) (c:ℝ→ℂ) (ω:ℂ)
    (hf:∀ x, HasDerivAt f (f' x) x) (hg:∀ x, HasDerivAt g (g' x) x)
    (hfc':Continuous f') (hgc':Continuous g') (hc:Continuous c)
    (hs:∀ x, star (c x)+c x=0)
    (hω:‖ω‖=1)
    (hfs:f 1=ω • f 0) (hgs:g 1=ω • g 0) :
    (∫ x in (0:ℝ)..1, ⟪f' x+c x • f x,g x⟫_ℂ) =
      -(∫ x in (0:ℝ)..1, ⟪f x,g' x+c x • g x⟫_ℂ) := by
  have hfc:Continuous f := continuous_iff_continuousAt.mpr (fun x=>(hf x).continuousAt)
  have hgc:Continuous g := continuous_iff_continuousAt.mpr (fun x=>(hg x).continuousAt)
  have hω' : star ω*ω=1 := by
    calc
      _ = (‖ω‖:ℂ)^2 := by
        simpa only [RCLike.inner_apply'] using (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) ω)
      _ = _ := by rw [hω]; norm_num
  have hend : ⟪f 1,g 1⟫_ℂ=⟪f 0,g 0⟫_ℂ := by
    rw [hfs,hgs,inner_smul_left,inner_smul_right,←mul_assoc]
    change (star ω*ω)*_ = _
    rw [hω',one_mul]
  have hd (x:ℝ) : HasDerivAt (fun t=>⟪f t,g t⟫_ℂ)
      (⟪f x,g' x⟫_ℂ+⟪f' x,g x⟫_ℂ) x := HasDerivAt.inner ℂ (hf x) (hg x)
  have hdc:Continuous (fun x=>⟪f x,g' x⟫_ℂ+⟪f' x,g x⟫_ℂ) :=
    (hfc.inner hgc').add (hfc'.inner hgc)
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hdc.intervalIntegrable 0 1)
  rw [hend,sub_self] at hz
  have he (x:ℝ) : ⟪f' x+c x • f x,g x⟫_ℂ+⟪f x,g' x+c x • g x⟫_ℂ =
      ⟪f x,g' x⟫_ℂ+⟪f' x,g x⟫_ℂ := by
    rw [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
    change ⟪f' x,g x⟫_ℂ+star (c x)*⟪f x,g x⟫_ℂ+
      (⟪f x,g' x⟫_ℂ+c x*⟪f x,g x⟫_ℂ)=_
    linear_combination (hs x)*⟪f x,g x⟫_ℂ
  have hLc : Continuous (fun x=>⟪f' x+c x • f x,g x⟫_ℂ) := (hfc'.add (hc.smul hfc)).inner hgc
  have hRc : Continuous (fun x=>⟪f x,g' x+c x • g x⟫_ℂ) := hfc.inner (hgc'.add (hc.smul hgc))
  have hL := hLc.intervalIntegrable (μ:=volume) 0 1
  have hR := hRc.intervalIntegrable (μ:=volume) 0 1
  have h := intervalIntegral.integral_add hL hR
  simp_rw [he] at h
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The same Green identity expressed on the true half-open physical cell,
so it plugs into the magnetic Haar product/Fubini norm. -/
theorem magnetic_green_Ico
    (f g f' g':ℝ→E) (c:ℝ→ℂ) (ω:ℂ)
    (hf:∀ x, HasDerivAt f (f' x) x) (hg:∀ x, HasDerivAt g (g' x) x)
    (hfc':Continuous f') (hgc':Continuous g') (hc:Continuous c)
    (hs:∀ x, star (c x)+c x=0) (hω:‖ω‖=1)
    (hfs:f 1=ω • f 0) (hgs:g 1=ω • g 0) :
    (∫ x in Ico (0:ℝ) 1, ⟪f' x+c x • f x,g x⟫_ℂ) =
      -(∫ x in Ico (0:ℝ) 1, ⟪f x,g' x+c x • g x⟫_ℂ) := by
  have h := magnetic_green_interval f g f' g' c ω hf hg hfc' hgc' hc hs hω hfs hgs
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] at h
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0:ℝ) 1 =ᵐ[volume] Ioc 0 1)]
  exact h


/-- Normalized unit Haar integral equals the real lifted unit-period
integral, with the actual Fourier zero coefficient as intermediary. -/
theorem unitCircle_integral_lift (q : UnitAddCircle→ℂ) :
    (∫ y, q y ∂AddCircle.haarAddCircle) = ∫ t in (0:ℝ)..1, q (t:UnitAddCircle) := by
  have h := fourierCoeff_eq_intervalIntegral q 0 (0:ℝ)
  simpa only [fourierCoeff,neg_zero,fourier_zero,one_smul,one_div,div_one,zero_add] using h

/-- Periodic Haar-direction Green identity, including the imaginary
magnetic connection from the other coordinate. -/
theorem magnetic_green_circle
    (f g f' g':UnitAddCircle→E) (c:UnitAddCircle→ℂ)
    (hf:∀ x:ℝ, HasDerivAt (fun t:ℝ=>f (t:UnitAddCircle)) (f' (x:UnitAddCircle)) x)
    (hg:∀ x:ℝ, HasDerivAt (fun t:ℝ=>g (t:UnitAddCircle)) (g' (x:UnitAddCircle)) x)
    (hfc':Continuous f') (hgc':Continuous g') (hc:Continuous c)
    (hs:∀ x, star (c x)+c x=0) :
    (∫ y, ⟪f' y+c y • f y,g y⟫_ℂ ∂AddCircle.haarAddCircle) =
      -(∫ y, ⟪f y,g' y+c y • g y⟫_ℂ ∂AddCircle.haarAddCircle) := by
  have hperiod : ((1:ℝ):UnitAddCircle)=((0:ℝ):UnitAddCircle) := by simp
  rw [unitCircle_integral_lift,unitCircle_integral_lift]
  apply magnetic_green_interval _ _ _ _ _ (1:ℂ) hf hg
    (hfc'.comp (AddCircle.continuous_mk' 1)) (hgc'.comp (AddCircle.continuous_mk' 1))
    (hc.comp (AddCircle.continuous_mk' 1)) (fun x=>hs x) (by norm_num)
  · rw [hperiod,one_smul]
  · rw [hperiod,one_smul]

/-- Actual product Haar integration of the slice Green identity. A fixed
coordinate is integrated with its own measure and the other coordinates
are spectators in the SAME joint integrable kernel. -/
theorem green_fubini_left {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]
    (L R:X×Y→ℂ) (hL:Integrable L (μ.prod ν)) (hR:Integrable R (μ.prod ν))
    (hslice:∀ᵐ y ∂ν, (∫ x,L (x,y) ∂μ)=-(∫ x,R (x,y) ∂μ)) :
    (∫ z,L z ∂(μ.prod ν))=-(∫ z,R z ∂(μ.prod ν)) := by
  rw [integral_prod_symm L hL,integral_prod_symm R hR,←integral_neg]
  exact integral_congr_ae hslice

theorem green_fubini_right {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]
    (L R:X×Y→ℂ) (hL:Integrable L (μ.prod ν)) (hR:Integrable R (μ.prod ν))
    (hslice:∀ᵐ x ∂μ, (∫ y,L (x,y) ∂ν)=-(∫ y,R (x,y) ∂ν)) :
    (∫ z,L z ∂(μ.prod ν))=-(∫ z,R z ∂(μ.prod ν)) := by
  rw [integral_prod L hL,integral_prod R hR,←integral_neg]
  exact integral_congr_ae hslice


end
end XuGap.MagneticGreen947
#print axioms XuGap.MagneticGreen947.magnetic_green_interval
#print axioms XuGap.MagneticGreen947.magnetic_green_Ico

#print axioms XuGap.MagneticGreen947.unitCircle_integral_lift
#print axioms XuGap.MagneticGreen947.magnetic_green_circle
#print axioms XuGap.MagneticGreen947.green_fubini_left
#print axioms XuGap.MagneticGreen947.green_fubini_right
