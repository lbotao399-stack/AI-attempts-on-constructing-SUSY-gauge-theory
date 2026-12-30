import Paper.Average
import Step08ActualDoubledReflection
import Step08ActualReflectionPfaffian
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- Actual undivided centered/exterior source covariance, all Grassmann
polynomials including zero modes.  Uses the author's own Berezin orientation. -/
theorem actual_reflection_centered_berezin (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField N) (hU : Regular U) (A : Grassmann N) :
    berezinOn (gaussianOn (onSpin chargeConj*overlap cut (reflectGauge cut μ U)) *
        subst (reflectionSourceFrame cut μ) A)=
      berezinOn (gaussianOn (onSpin chargeConj*overlap cut U)*A) := by
  have h := reflection_charge_operator_congr cut μ (overlap cut U)
  rw [actualOverlap_reflection cut μ U hU] at h
  exact berezin_change h.symm (reflectionSourceFrame_det cut μ) A

/-- Literal diagonal action on the σ,λ pair, not a chosen Gaussian block. -/
def reflectionPairFrame (cut : Lattice N) (μ : Fin 4) :
    Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ :=
  fromBlocks (reflectionSourceFrame cut μ) 0 0 (reflectionSourceFrame cut μ)

theorem reflectionPairFrame_det (cut : Lattice N) (μ : Fin 4) :
    det (reflectionPairFrame cut μ)=1 := by
  unfold reflectionPairFrame
  rw [det_fromBlocks_zero₂₁,reflectionSourceFrame_det,mul_one]

theorem actual_reflection_pair_kernel (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField N) (hU : Regular U) :
    (reflectionPairFrame cut μ)ᵀ*kernel cut U*reflectionPairFrame cut μ =
      kernel cut (reflectGauge cut μ U) := by
  let R := reflectionSourceFrame cut μ
  let C : FieldOp N := onSpin chargeConj
  let D := overlap cut U
  let Dr := overlap cut (reflectGauge cut μ U)
  have hc : Rᵀ*C*R=C := reflectionSourceFrame_charge cut μ
  have hd : Rᵀ*(C*D)*R=C*Dr := by
    have h := reflection_charge_operator_congr cut μ (overlap cut U)
    rw [actualOverlap_reflection cut μ U hU] at h
    exact h.symm
  change (fromBlocks R 0 0 R)ᵀ*fromBlocks (-C) C C (C*(D-1))*fromBlocks R 0 0 R =
    fromBlocks (-C) C C (C*(Dr-1))
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_zero,zero_mul,mul_zero,zero_add,add_zero,mul_neg,neg_mul,neg_zero,hc]
  have hbot : Rᵀ*(C*(D-1))*R=C*(Dr-1) := by
    simp only [mul_sub,sub_mul,mul_one,hd,hc]
  rw [hbot]

theorem actual_reflection_contact_fiber (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField N) (hU : Regular U) (A : Grassmann N) :
    fiber cut (reflectGauge cut μ U) (subst (reflectionSourceFrame cut μ) A)=fiber cut U A := by
  have h := berezin_change (actual_reflection_pair_kernel cut μ U hU)
    (reflectionPairFrame_det cut μ) (subst first A)
  rw [subst_comp] at h
  have hf : (first : Matrix (Component N) (Component N ⊕ Component N) ℂ)*reflectionPairFrame cut μ=
      reflectionSourceFrame cut μ*first := by
    unfold reflectionPairFrame
    exact (first_mul (reflectionSourceFrame cut μ) 0 (reflectionSourceFrame cut μ)).symm
  rw [hf] at h
  have hs := subst_comp (reflectionSourceFrame cut μ) (first : Matrix (Component N) (Component N ⊕ Component N) ℂ) A
  change berezinOn (gaussianOn (kernel cut (reflectGauge cut μ U))*subst first (subst (reflectionSourceFrame cut μ) A)) = _
  exact (congrArg (fun y => berezinOn (gaussianOn (kernel cut (reflectGauge cut μ U))*y)) hs).trans h

/-- Actual doubled microscopic gauge geometry and complete centered fermion source. -/
theorem actual_doubled_reflection_centered_berezin (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField (N*2)) (hU : Regular (fermionLinks U)) (A : Grassmann N) :
    berezinOn (gaussianOn (onSpin chargeConj*overlap cut (fermionLinks (doubledReflectGauge cut μ U))) *
        subst (reflectionSourceFrame cut μ) A)=
      berezinOn (gaussianOn (onSpin chargeConj*overlap cut (fermionLinks U))*A) := by
  rw [actual_fermionLinks_doubled_reflection]
  exact actual_reflection_centered_berezin cut μ (fermionLinks U) hU A

#print axioms actual_reflection_centered_berezin
#print axioms reflectionPairFrame_det
#print axioms actual_reflection_pair_kernel
#print axioms actual_reflection_contact_fiber
#print axioms actual_doubled_reflection_centered_berezin
end
end Paper
