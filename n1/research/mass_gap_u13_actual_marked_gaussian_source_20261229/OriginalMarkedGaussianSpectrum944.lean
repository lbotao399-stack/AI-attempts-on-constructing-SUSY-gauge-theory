import XuGap.OriginalMarkedGaussianWhiten944
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.StarOrdered

/-! Actual common covariance spectrum: C is inverse precision Q;
T is the actual PSD quadratic tilt and T≤Q/2 in form order.
The transformed eigenvalues are bounded and trace equals trace(C T).
This plus GaussianChange makes the finite real Gaussian determinant
bound exact in the original coordinates. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalWhitenTrace944 (C Q T M:Matrix ι ι ℝ) (u:ι→ℝ)
    (hC:Q*C=1) (hM:star M*Q*M=1) (hT:star M*T*M=diagonal u) :
    ∑ i,u i=trace (C*T) := by
  have h1:star M*(Q*M)=1:=by simpa [Matrix.mul_assoc] using hM
  have h2:(Q*M)*star M=1:=Matrix.mul_eq_one_comm.mp h1
  have h3:Q*(M*star M)=1:=by simpa [Matrix.mul_assoc] using h2
  have h4:M*star M=C:= (Matrix.inv_eq_right_inv h3).symm.trans (Matrix.inv_eq_right_inv hC)
  calc
    _=trace (diagonal u):=(trace_diagonal u).symm
    _=trace (star M*T*M):=by rw [hT]
    _=trace (M*(star M*T)):=trace_mul_comm _ _
    _=trace (C*T):=by rw [←Matrix.mul_assoc,h4]

theorem originalWhitenSpectrum944 (C Q T:Matrix ι ι ℝ)
    (hQ:Q.PosDef) (hC:Q*C=1)
    (hT:T.PosSemidef) (hHalf:((1/2:ℝ) • Q-T).PosSemidef) :
    ∃ M:Matrix ι ι ℝ, ∃ u:ι→ℝ, M.det≠0 ∧ star M*Q*M=1 ∧ star M*T*M=diagonal u ∧
      (∀ i,0≤u i) ∧ (∀ i,u i≤1/2) ∧ (∑ i,u i=trace (C*T)) := by
  obtain ⟨M,u,hM,hq,ht⟩:=originalWhitenTilt944 Q T hQ hT.1
  refine ⟨M,u,hM,hq,ht,?_,?_,originalWhitenTrace944 C Q T M u hC hq ht⟩
  · have h:=hT.conjTranspose_mul_mul_same M
    change (star M*T*M).PosSemidef at h
    rw [ht] at h
    exact posSemidef_diagonal_iff.mp h
  · have h:=hHalf.conjTranspose_mul_mul_same M
    change (star M*((1/2:ℝ) • Q-T)*M).PosSemidef at h
    have e:star M*((1/2:ℝ) • Q-T)*M=(1/2:ℝ) • (star M*Q*M) - star M*T*M := by
      rw [Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc]
    rw [e,hq,ht] at h
    have d:(1/2:ℝ) • (1:Matrix ι ι ℝ)-diagonal u=diagonal (fun i=>1/2-u i) := by
      ext i j
      by_cases h:i=j
      · subst j; simp [Matrix.one_apply]
      · simp [Matrix.one_apply,Matrix.diagonal_apply,h]
    rw [d] at h
    intro i
    have hh:=posSemidef_diagonal_iff.mp h i
    linarith

#print axioms originalWhitenTrace944
#print axioms originalWhitenSpectrum944
end
end XuGap
