import ActualOldNativeSameWindowResolventEntry432
/-! Exact finite same-window resolvent second identity, preserving
ordered noncommuting factors. The linear term is not discarded. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeSameWindowResolventSecond432
    (A Aflat:Matrix I I ℝ)(m u:ℝ)(hm:0<m)(hu:0≤u)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix I I ℝ)).PosSemidef):
    let R:=(A+u•(1:Matrix I I ℝ))⁻¹
    let R0:=(Aflat+u•(1:Matrix I I ℝ))⁻¹
    let Δ:=A-Aflat
    R0-R=R0*Δ*R0-R0*Δ*R*Δ*R0:=by
  classical
  let C:=Aflat+u•(1:Matrix I I ℝ)
  let D:=A+u•(1:Matrix I I ℝ)
  let μ:=m+u
  have hμ:0<μ:=by dsimp [μ];linarith
  have hC:=actualOldNativeShiftedFloor432 Aflat m u hF
  have hD:=actualOldNativeShiftedFloor432 A m u hA
  have hpC:=actualOldNativePositiveFloorPosDef432 C μ hμ hC
  have hpD:=actualOldNativePositiveFloorPosDef432 D μ hμ hD
  have hCd:=((Matrix.isUnit_iff_isUnit_det _).mp hpC.isUnit)
  have hDd:=((Matrix.isUnit_iff_isUnit_det _).mp hpD.isUnit)
  have hCi:C⁻¹*C=1:=Matrix.nonsing_inv_mul _ hCd
  have hCi':C*C⁻¹=1:=Matrix.mul_nonsing_inv _ hCd
  have hDi:D*D⁻¹=1:=Matrix.mul_nonsing_inv _ hDd
  have hDi':D⁻¹*D=1:=Matrix.nonsing_inv_mul _ hDd
  have hΔ:A-Aflat=D-C:=by dsimp [C,D];abel
  have h1:C⁻¹-D⁻¹=C⁻¹*(A-Aflat)*D⁻¹:=by
    rw [hΔ,mul_sub,sub_mul,mul_assoc C⁻¹ D D⁻¹,hDi,mul_one,hCi,one_mul]
  have h2:C⁻¹-D⁻¹=D⁻¹*(A-Aflat)*C⁻¹:=by
    rw [hΔ,mul_sub,sub_mul,hDi',one_mul,mul_assoc D⁻¹ C C⁻¹,hCi',mul_one]
  change C⁻¹-D⁻¹=C⁻¹*(A-Aflat)*C⁻¹-C⁻¹*(A-Aflat)*D⁻¹*(A-Aflat)*C⁻¹
  calc
    _=C⁻¹*(A-Aflat)*D⁻¹:=h1
    _=C⁻¹*(A-Aflat)*(C⁻¹-(C⁻¹-D⁻¹)):=by abel_nf
    _=_:=by rw [h2]; noncomm_ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameWindowResolventSecond432
