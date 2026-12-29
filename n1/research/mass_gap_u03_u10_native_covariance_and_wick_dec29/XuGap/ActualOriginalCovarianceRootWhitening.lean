import XuGap.ActualOriginalCovarianceSqrtLipschitz
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace XuGap
noncomputable section
open Matrix
variable {n:Type} [Fintype n] [DecidableEq n]
/-- Canonical actual covariance root has nonzero determinant and satisfies
the whitening identity against the actual named inverse precision, not
an independently fitted covariance. -/
theorem actualCovarianceCanonicalWhitening (C Q:Matrix n n ℝ)
    (hC:C.PosSemidef)(hQ:Q*C=1):
    hC.sqrt.det≠0 ∧ hC.sqrt.transpose*Q*hC.sqrt=1:=by
  let S:=hC.sqrt
  have hS:S*S=C:=hC.sqrt_mul_self
  have hD:C.det≠0:=by
    have h:=congrArg Matrix.det hQ
    rw [Matrix.det_mul,Matrix.det_one] at h
    intro h0
    rw [h0,mul_zero] at h
    norm_num at h
  have hSD:S.det≠0:=by
    intro h0
    apply hD
    have h:=congrArg Matrix.det hS
    rw [Matrix.det_mul,h0,mul_zero] at h
    exact h.symm
  have hI:IsUnit S.det:=isUnit_iff_ne_zero.mpr hSD
  let R:=S⁻¹
  have hSR:S*R=1:=Matrix.mul_nonsing_inv _ hI
  have hRS:R*S=1:=Matrix.nonsing_inv_mul _ hI
  have hCR:C*(R*R)=1:=by
    rw [←hS]
    calc
      _=S*(S*R)*R:=by noncomm_ring
      _=1:=by rw [hSR,mul_one,hSR]
  have hQR:Q=R*R:=by
    calc
      Q=Q*(C*(R*R)):=by rw [hCR,mul_one]
      _=R*R:=by rw [←Matrix.mul_assoc,hQ,one_mul]
  have hsym:S.transpose=S:=by
    have hs:hC.sqrt.conjTranspose=hC.sqrt:=hC.posSemidef_sqrt.1
    change S.conjTranspose=S at hs
    ext i j
    have h:=congrFun (congrFun hs i) j
    simpa [Matrix.conjTranspose_apply,Matrix.transpose_apply] using h
  refine ⟨hSD,?_⟩
  change S.transpose*Q*S=1
  rw [hsym,hQR]
  calc
    _=(S*R)*(R*S):=by noncomm_ring
    _=1:=by rw [hSR,hRS,mul_one]
#print axioms actualCovarianceCanonicalWhitening
end
end XuGap
