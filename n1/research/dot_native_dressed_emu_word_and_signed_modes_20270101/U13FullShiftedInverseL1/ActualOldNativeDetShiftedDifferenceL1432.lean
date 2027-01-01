import ActualOldNativeDetShiftedSignedIntegral432
/-! Direct L1 of true shifted full resolvent minus own Rtilde.
No rearrangement of a conditionally convergent series. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetShiftedDifferenceL1432
    (A:Matrix I I ℝ)(R:ℝ→Matrix I I ℝ)(M0 KR KE:ℝ)(hM:0<M0)(hR:0≤KR)(hE:0≤KE)
    (hU:∀u:ℝ,0≤u→IsUnit ((A+u•(1:Matrix I I ℝ)).det))
    (hIn:∀u:ℝ,0≤u→‖(A+u•(1:Matrix I I ℝ))⁻¹‖≤KR/(M0+u))
    (hEn:∀u:ℝ,0≤u→‖(A+u•(1:Matrix I I ℝ))*R u-1‖≤KE/(M0+u))
    (i j:I)
    (hCont:ContinuousOn (fun u:ℝ=>((A+u•(1:Matrix I I ℝ))⁻¹-R u) i j) (Ici 0)):
    IntegrableOn (fun u:ℝ=>((A+u•(1:Matrix I I ℝ))⁻¹-R u) i j) (Ioi 0):=by
  obtain ⟨hi,_⟩:=actualOldNativeShiftedInverseSquareL1432 M0 hM
  apply (hi.const_mul (KR*KE)).mono' ((hCont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0:0≤u:=le_of_lt hu
  let B:=A+u•(1:Matrix I I ℝ)
  have hEq:B⁻¹-R u= -(B⁻¹*(B*R u-1)):=by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.nonsing_inv_mul_cancel_left _ _ (hU u hu0),neg_sub]
  change ‖(B⁻¹-R u) i j‖≤_
  rw [Real.norm_eq_abs,hEq]
  calc
    _≤‖-(B⁻¹*(B*R u-1))‖:=actualOldNativeDetNormEntry432 _ i j
    _≤(KR/(M0+u))*(KE/(M0+u)):=by
      rw [norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul (hIn u hu0) (hEn u hu0) (norm_nonneg _) (by positivity))
    _=_:=by field_simp [show M0+u≠0 by linarith] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetShiftedDifferenceL1432
