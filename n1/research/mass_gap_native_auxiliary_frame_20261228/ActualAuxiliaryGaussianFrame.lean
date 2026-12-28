import Mathlib
namespace XuGap.ActualAuxiliaryGaussianFrame
noncomputable section
open MeasureTheory
open scoped ENNReal
variable {I:Type*} [Fintype I]

/-- The finite real local Gaussian chart changes by an ordinary
unimodular linear frame, not by a new scalar normalization. -/
theorem frame_volume (T:(I→ℝ)→ₗ[ℝ] (I→ℝ))
    (hdet:|LinearMap.det T|=1) :
    MeasurePreserving T volume volume := by
  have hd : LinearMap.det T≠0:=by intro hz; simp [hz] at hdet
  refine ⟨T.continuous_on_pi.measurable,?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hd,abs_inv,hdet,inv_one,ENNReal.ofReal_one,one_smul]

/-- Whole normalized local integrals are equal under the exact same
covariance frame change. The proof compares the undivided numerator
and denominator before taking their ratio; signed coefficients may
be included in F. -/
theorem frame_normalized (T:(I→ℝ)→ₗ[ℝ] (I→ℝ))
    (hdet:|LinearMap.det T|=1)
    (w v:(I→ℝ)→ℝ) (F G:(I→ℝ)→ℝ)
    (hw:AEStronglyMeasurable w volume)
    (hF:AEStronglyMeasurable (fun x=>w x*F x) volume)
    (hv:∀ x,v x=w (T x)) (hG:∀ x,G x=F (T x)) :
    (∫ x,v x)=∫ x,w x ∧
    (∫ x,v x*G x)=∫ x,w x*F x ∧
    (∫ x,v x*G x)/(∫ x,v x)=(∫ x,w x*F x)/(∫ x,w x) := by
  have hp:=frame_volume T hdet
  have h1 : (∫ x,v x)=∫ x,w x := by
    simp_rw [hv]
    rw [←hp.map_eq] at hw
    have he:=(integral_map hp.measurable.aemeasurable hw).symm
    rw [hp.map_eq] at he
    exact he
  have h2 : (∫ x,v x*G x)=∫ x,w x*F x := by
    simp_rw [hv,hG]
    rw [←hp.map_eq] at hF
    have he:=(integral_map hp.measurable.aemeasurable hF).symm
    rw [hp.map_eq] at he
    exact he
  exact ⟨h1,h2,by rw [h1,h2]⟩

theorem affine_frame_volume (T:(I→ℝ)→ₗ[ℝ] (I→ℝ))
    (hdet:|LinearMap.det T|=1) (m:I→ℝ) :
    MeasurePreserving (fun x=>T x+m) volume volume :=
  (measurePreserving_add_right volume m).comp (frame_volume T hdet)

theorem affine_frame_normalized (T:(I→ℝ)→ₗ[ℝ] (I→ℝ))
    (hdet:|LinearMap.det T|=1) (m:I→ℝ)
    (w v:(I→ℝ)→ℝ) (F G:(I→ℝ)→ℝ)
    (hw:AEStronglyMeasurable w volume)
    (hF:AEStronglyMeasurable (fun x=>w x*F x) volume)
    (hv:∀ x,v x=w (T x+m)) (hG:∀ x,G x=F (T x+m)) :
    (∫ x,v x)=∫ x,w x ∧
    (∫ x,v x*G x)=∫ x,w x*F x ∧
    (∫ x,v x*G x)/(∫ x,v x)=(∫ x,w x*F x)/(∫ x,w x) := by
  have hp:=affine_frame_volume T hdet m
  have h1 : (∫ x,v x)=∫ x,w x := by
    simp_rw [hv]
    rw [←hp.map_eq] at hw
    have he:=(integral_map hp.measurable.aemeasurable hw).symm
    rw [hp.map_eq] at he
    exact he
  have h2 : (∫ x,v x*G x)=∫ x,w x*F x := by
    simp_rw [hv,hG]
    rw [←hp.map_eq] at hF
    have he:=(integral_map hp.measurable.aemeasurable hF).symm
    rw [hp.map_eq] at he
    exact he
  exact ⟨h1,h2,by rw [h1,h2]⟩

variable [DecidableEq I]

theorem orthogonal_frame_det (Q:Matrix I I ℝ) (hQ:Q.transpose*Q=1) :
    |LinearMap.det (Matrix.toLin' Q)|=1 := by
  have h:=congrArg Matrix.det hQ
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  rw [LinearMap.det_toLin']
  nlinarith [abs_nonneg Q.det,sq_abs Q.det]

theorem orthogonal_frame_volume (Q:Matrix I I ℝ) (hQ:Q.transpose*Q=1) :
    MeasurePreserving (Matrix.toLin' Q) volume volume :=
  frame_volume _ (orthogonal_frame_det Q hQ)

#print axioms orthogonal_frame_det
#print axioms orthogonal_frame_volume
#print axioms affine_frame_volume
#print axioms affine_frame_normalized
#print axioms frame_volume
#print axioms frame_normalized
end
end XuGap.ActualAuxiliaryGaussianFrame
