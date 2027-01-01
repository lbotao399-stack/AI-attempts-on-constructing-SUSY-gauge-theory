import Step05ActualNativeP2StationarityReceiver432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Once actual cubic-force gauge neutrality is proved from the
same nonlinear physical gauge action, the exchange term is independent
of the gauge completion. No gauge neutrality is assumed for the actual
emitter here. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {I K:Type}[Fintype I][Fintype K][DecidableEq I][DecidableEq K]

theorem rawTopNativeGaugeNeutralForceExchange432
    (Q:Matrix I I ℝ)(R:Matrix I K ℝ)(L L':Matrix K I ℝ)(f:I→ℝ)
    (hQ:Qᵀ=Q)(hR:Q*R=0)(hf:Rᵀ*ᵥf=0)
    (hL:IsUnit (L*R).det)(hL':IsUnit (L'*R).det)
    (hA:IsUnit (Q+Lᵀ*L).det)(hA':IsUnit (Q+L'ᵀ*L').det)
    (hKernel:∀v:I→ℝ,Q*ᵥv=0→∃q:K→ℝ,R*ᵥq=v):
    f⬝ᵥ((Q+Lᵀ*L)⁻¹*ᵥf)=f⬝ᵥ((Q+L'ᵀ*L')⁻¹*ᵥf):=by
  let u:=(Q+Lᵀ*L)⁻¹*ᵥf
  let v:=(Q+L'ᵀ*L')⁻¹*ᵥf
  have hu:(Q+Lᵀ*L)*ᵥu=f:=by
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hA,Matrix.one_mulVec]
  have hv:(Q+L'ᵀ*L')*ᵥv=f:=by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hA',Matrix.one_mulVec]
  have hGauge (Z:Matrix K I ℝ)(hZ:IsUnit (Z*R).det)(p:I→ℝ)
      (hp:(Q+Zᵀ*Z)*ᵥp=f): Q*ᵥp=f:=by
    have hRt:Rᵀ*Q=0:=by
      have h:=congrArg Matrix.transpose hR
      simpa [Matrix.transpose_mul,hQ] using h
    have he:=congrArg (fun x=>Rᵀ*ᵥx) hp
    rw [hf,Matrix.mulVec_mulVec,Matrix.mul_add,hRt,zero_add,←Matrix.mul_assoc,←Matrix.transpose_mul,
      ←Matrix.mulVec_mulVec] at he
    have hZt:IsUnit ((Z*R)ᵀ).det:=by rw [Matrix.det_transpose]; exact hZ
    have hh:=congrArg (fun x=>((Z*R)ᵀ)⁻¹*ᵥx) he
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hZt,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,hh,Matrix.mulVec_zero,add_zero] at hp
    exact hp
  have hzero:Q*ᵥ(u-v)=0:=by
    rw [Matrix.mulVec_sub,hGauge L hL u hu,hGauge L' hL' v hv,sub_self]
  obtain ⟨q,hq⟩:=hKernel (u-v) hzero
  have hpair:f⬝ᵥ(u-v)=0:=by
    rw [←hq,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hf,zero_dotProduct]
  rw [dotProduct_sub] at hpair
  exact sub_eq_zero.mp hpair

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeNeutralForceExchange432
