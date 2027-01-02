import Step05ActualNativeMat2StarCLM432
import Step05ActualRawTopPhysicalFaceLieSeries432Rebound
/-! Actual off-flat noise derivative is not the negative right-trivial
DQ exactly. Its defect is multiplication by the same coarse discrepancy
D−1. This is the first-order O(t‖a‖) needed in the remote annular
affine residual, before Taylor remainder. No change of predictor law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

theorem actualOldNativeOffFlatNoiseDerivativeIdentity432
    (V:SU2)(Q:ℝ→SU2)(s:ℝ)(A:Mat2)
    (hQ:HasDerivAt (fun u=>fundamental (Q u)) A s)(c:Fin 3):
    let D:=fundamental (V*(Q s)⁻¹)
    let dq:=A*star (fundamental (Q s))
    HasDerivAt (fun u=>colorCoeff (fundamental (V*(Q u)⁻¹)) c)
      (-colorCoeff (D*dq) c) s:=by
  intro D dq
  let S:=rawTopNativeMat2StarCLM432
  have hS:HasDerivAt (fun u=>star (fundamental (Q u))) (star A) s:=by
    change HasDerivAt (S∘(fun u=>fundamental (Q u))) (S A) s
    exact S.hasFDerivAt.comp_hasDerivAt s hQ
  have hU:HasDerivAt (fun u=>fundamental (Q u)*star (fundamental (Q u)))
      (A*star (fundamental (Q s))+fundamental (Q s)*star A) s:=hQ.mul hS
  have hUeq:(fun u=>fundamental (Q u)*star (fundamental (Q u)))=(fun _ :ℝ=>(1:Mat2)):=by
    funext u
    exact fund_unitaryR (Q u)
  rw [hUeq] at hU
  have hz:A*star (fundamental (Q s))+fundamental (Q s)*star A=0:=
    hU.unique (hasDerivAt_const s (1:Mat2))
  have hZ:fundamental (Q s)*star A= -dq:=by
    unfold dq
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using hz
  have hA:star A= -(star (fundamental (Q s))*dq):=by
    calc
      star A=star (fundamental (Q s))*(fundamental (Q s)*star A):=by
        rw [←mul_assoc,fund_unitaryL,one_mul]
      _=-(star (fundamental (Q s))*dq):=by rw [hZ,mul_neg]
  have hM:HasDerivAt (fun u=>fundamental (V*(Q u)⁻¹)) (-(D*dq)) s:=by
    have hh:=hS.const_mul (fundamental V)
    have he:(fun u=>fundamental (V*(Q u)⁻¹))=
        (fun u=>fundamental V*star (fundamental (Q u))):=by
      funext u
      rw [fund_mul,fund_inv]
    rw [he]
    have hM0:fundamental V*star A= -(D*dq):=by
      rw [hA,mul_neg,←mul_assoc]
      unfold D
      rw [fund_mul,fund_inv]
    rw [hM0] at hh
    exact hh
  let L:=rawTopColorCoeffCLM432 c
  have h:=L.hasFDerivAt.comp_hasDerivAt s hM
  change HasDerivAt (fun u=>L (fundamental (V*(Q u)⁻¹))) (-L (D*dq)) s
  rw [←map_neg]
  exact h

/-- Literal off-flat correction with the original right-trivialized Q
read. The discrepancy factor is the same group V Q(s)^−1. -/
theorem actualOldNativeOffFlatNoiseDerivativeError432
    (V:SU2)(Q:ℝ→SU2)(s:ℝ)(A:Mat2)
    (hQ:HasDerivAt (fun u=>fundamental (Q u)) A s)(c:Fin 3):
    let D:=fundamental (V*(Q s)⁻¹)
    let dq:=A*star (fundamental (Q s))
    |deriv (fun u=>colorCoeff (fundamental (V*(Q u)⁻¹)) c) s+colorCoeff dq c|≤
      ‖rawTopColorCoeffCLM432 c‖*‖D-1‖*‖dq‖:=by
  intro D dq
  have hd:deriv (fun u=>colorCoeff (fundamental (V*(Q u)⁻¹)) c) s=
      -colorCoeff (D*dq) c:=(actualOldNativeOffFlatNoiseDerivativeIdentity432 V Q s A hQ c).deriv
  rw [hd]
  let L:=rawTopColorCoeffCLM432 c
  have he: -colorCoeff (D*dq) c+colorCoeff dq c= -(L ((D-1)*dq)):=by
    rw [sub_mul,one_mul]
    change -L (D*dq)+L dq= -L (D*dq-dq)
    rw [map_sub]
    ring
  rw [he,abs_neg,←Real.norm_eq_abs]
  exact (L.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (norm_mul_le (D-1) dq) (norm_nonneg _)).trans_eq (by ring))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOffFlatNoiseDerivativeIdentity432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOffFlatNoiseDerivativeError432
