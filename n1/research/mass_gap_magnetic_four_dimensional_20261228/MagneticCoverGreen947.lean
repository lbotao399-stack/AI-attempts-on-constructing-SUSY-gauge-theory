import XuGap.MagneticSliceDerivatives947
import XuGap.MagneticRectangleGreen947
namespace XuGap.MagneticCoverGreen947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticCoverDescent947 XuGap.MagneticCoverCov947
open XuGap.MagneticSliceDerivatives947 XuGap.MagneticGreen947 XuGap.MagneticRectangleGreen947
open XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

def cRect (m n:ℕ) (i:Fin 4) (z:HaarRect) : ℂ :=
  ![0,-(2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(z.1.1:ℂ)),
    0,-(2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(z.2.1:ℂ))] i

theorem cRect_continuous (m n:ℕ) (i:Fin 4) : Continuous (cRect m n i) := by
  fin_cases i
  · exact continuous_const
  · change Continuous (fun z:HaarRect=>-(2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(z.1.1:ℂ)))
    fun_prop
  · exact continuous_const
  · change Continuous (fun z:HaarRect=>-(2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(z.2.1:ℂ)))
    fun_prop

theorem cRect_anti (m n:ℕ) (i:Fin 4) (z:HaarRect) : star (cRect m n i z)+cRect m n i z=0 := by
  fin_cases i <;> simp [cRect,Complex.star_def]

theorem cov_descend_eq (m n:ℕ) (i:Fin 4) (f:MagCoord→Spin)
    (hf:Differentiable ℝ f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (z:HaarRect) :
    descend (cov (magneticC m n) i f) z=
      descend (pD i f) z+cRect m n i z • descend f z := by
  obtain ⟨x,rfl⟩ := chart_surjective z
  rw [descend_chart (cov (magneticC m n) i f) (cov_periodic_y m n i 1 (Or.inl rfl) f hf h1)
      (cov_periodic_y m n i 3 (Or.inr rfl) f hf h3),
    descend_chart (pD i f) (partial_periodic_y i 1 f hf h1) (partial_periodic_y i 3 f hf h3),
    descend_chart f h1 h3]
  fin_cases i <;> rfl

/-- Physical coordinate-wise Green on the actual four-dimensional
magnetic Haar product. For each x-coordinate only its own physical
seam is needed; no cross-plane second derivative is assumed here. -/
theorem cover_cov_green (m n:ℕ) (i:Fin 4) (f g:MagCoord→Spin)
    (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g)
    (hf1:∀ x,f (x+e 1)=f x) (hf3:∀ x,f (x+e 3)=f x)
    (hg1:∀ x,g (x+e 1)=g x) (hg3:∀ x,g (x+e 3)=g x)
    (hf0:i=0→∀ x,f (x+e 0)=phase m n 0 x • f x)
    (hg0:i=0→∀ x,g (x+e 0)=phase m n 0 x • g x)
    (hf2:i=2→∀ x,f (x+e 2)=phase m n 2 x • f x)
    (hg2:i=2→∀ x,g (x+e 2)=phase m n 2 x • g x) :
    (∫ z,⟪descend (cov (magneticC m n) i f) z,descend g z⟫_ℂ ∂(magMeasure.prod magMeasure)) =
      -(∫ z,⟪descend f z,descend (cov (magneticC m n) i g) z⟫_ℂ ∂(magMeasure.prod magMeasure)) := by
  letI := magMeasure_finite
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  let F := descend f
  let G := descend g
  let Fx := descend (pD i f)
  let Gx := descend (pD i g)
  let c := cRect m n i
  have hF : Continuous F := descend_continuous f hf.continuous hf1 hf3
  have hG : Continuous G := descend_continuous g hg.continuous hg1 hg3
  have hFx : Continuous Fx := descend_continuous (pD i f)
    ((hf.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const))
    (partial_periodic_y i 1 f hfd hf1) (partial_periodic_y i 3 f hfd hf3)
  have hGx : Continuous Gx := descend_continuous (pD i g)
    ((hg.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const))
    (partial_periodic_y i 1 g hgd hg1) (partial_periodic_y i 3 g hgd hg3)
  have hc := cRect_continuous m n i
  let L : HaarRect→ℂ := fun z=>⟪Fx z+c z • F z,G z⟫_ℂ
  let R : HaarRect→ℂ := fun z=>⟪F z,Gx z+c z • G z⟫_ℂ
  have hLc : Continuous L := (hFx.add (hc.smul hF)).inner hG
  have hRc : Continuous R := hF.inner (hGx.add (hc.smul hG))
  have hLi : Integrable L (magMeasure.prod magMeasure) := (continuous_product_memLp 1 L hLc).integrable (by norm_num)
  have hRi : Integrable R (magMeasure.prod magMeasure) := (continuous_product_memLp 1 R hRc).integrable (by norm_num)
  simp_rw [cov_descend_eq m n i f hfd hf1 hf3,cov_descend_eq m n i g hgd hg1 hg3]
  change (∫ z,L z ∂(magMeasure.prod magMeasure))=-(∫ z,R z ∂(magMeasure.prod magMeasure))
  fin_cases i
  · apply green_fubini_left _ _ L R hLi hRi
    filter_upwards [] with z
    exact rectangle_green_x (fun w=>F (w,z)) (fun w=>G (w,z))
      (fun w=>Fx (w,z)) (fun w=>Gx (w,z)) (fun w=>c (w,z)) (fourier (m:ℤ))
      (hF.comp (continuous_id.prodMk continuous_const))
      (hG.comp (continuous_id.prodMk continuous_const))
      (hFx.comp (continuous_id.prodMk continuous_const))
      (hGx.comp (continuous_id.prodMk continuous_const))
      (hc.comp (continuous_id.prodMk continuous_const))
      (fun x y=>desc_first_x_deriv f hfd hf1 hf3 x y z)
      (fun x y=>desc_first_x_deriv g hgd hg1 hg3 x y z)
      (fun w=>cRect_anti m n 0 (w,z)) (fun y=>by simp [fourier_norm])
      (fun y=>by simpa using desc_first_x_seam m n f hf1 hf3 (hf0 rfl) 0 y z)
      (fun y=>by simpa using desc_first_x_seam m n g hg1 hg3 (hg0 rfl) 0 y z)
  · apply green_fubini_left _ _ L R hLi hRi
    filter_upwards [] with z
    exact rectangle_green_y (fun w=>F (w,z)) (fun w=>G (w,z))
      (fun w=>Fx (w,z)) (fun w=>Gx (w,z)) (fun w=>c (w,z))
      (hF.comp (continuous_id.prodMk continuous_const))
      (hG.comp (continuous_id.prodMk continuous_const))
      (hFx.comp (continuous_id.prodMk continuous_const))
      (hGx.comp (continuous_id.prodMk continuous_const))
      (hc.comp (continuous_id.prodMk continuous_const))
      (fun x y=>desc_first_y_deriv f hfd hf1 hf3 x y z)
      (fun x y=>desc_first_y_deriv g hgd hg1 hg3 x y z)
      (fun w=>cRect_anti m n 1 (w,z))
  · apply green_fubini_right _ _ L R hLi hRi
    filter_upwards [] with z
    exact rectangle_green_x (fun w=>F (z,w)) (fun w=>G (z,w))
      (fun w=>Fx (z,w)) (fun w=>Gx (z,w)) (fun w=>c (z,w)) (fourier (n:ℤ))
      (hF.comp (continuous_const.prodMk continuous_id))
      (hG.comp (continuous_const.prodMk continuous_id))
      (hFx.comp (continuous_const.prodMk continuous_id))
      (hGx.comp (continuous_const.prodMk continuous_id))
      (hc.comp (continuous_const.prodMk continuous_id))
      (fun x y=>desc_second_x_deriv f hfd hf1 hf3 x y z)
      (fun x y=>desc_second_x_deriv g hgd hg1 hg3 x y z)
      (fun w=>cRect_anti m n 2 (z,w)) (fun y=>by simp [fourier_norm])
      (fun y=>by simpa using desc_second_x_seam m n f hf1 hf3 (hf2 rfl) 0 y z)
      (fun y=>by simpa using desc_second_x_seam m n g hg1 hg3 (hg2 rfl) 0 y z)
  · apply green_fubini_right _ _ L R hLi hRi
    filter_upwards [] with z
    exact rectangle_green_y (fun w=>F (z,w)) (fun w=>G (z,w))
      (fun w=>Fx (z,w)) (fun w=>Gx (z,w)) (fun w=>c (z,w))
      (hF.comp (continuous_const.prodMk continuous_id))
      (hG.comp (continuous_const.prodMk continuous_id))
      (hFx.comp (continuous_const.prodMk continuous_id))
      (hGx.comp (continuous_const.prodMk continuous_id))
      (hc.comp (continuous_const.prodMk continuous_id))
      (fun x y=>desc_second_y_deriv f hfd hf1 hf3 x y z)
      (fun x y=>desc_second_y_deriv g hgd hg1 hg3 x y z)
      (fun w=>cRect_anti m n 3 (z,w))

end
end XuGap.MagneticCoverGreen947
#print axioms XuGap.MagneticCoverGreen947.cRect_continuous
#print axioms XuGap.MagneticCoverGreen947.cRect_anti
#print axioms XuGap.MagneticCoverGreen947.cov_descend_eq
#print axioms XuGap.MagneticCoverGreen947.cover_cov_green
