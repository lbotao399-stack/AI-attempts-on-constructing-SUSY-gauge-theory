import Step05ActualNativeStationaryGaugeReceiver432

/-! Exact gauge correction from any stationary representative to the
same completed inverse. No assumption that the original A0B already
lies in the L0 slice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
variable {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

theorem rawTopNativeStationaryGaugeRepresentative432
    (Q:Matrix I I ℝ)(L:Matrix J I ℝ)(R:Matrix I J ℝ)(G:Matrix J J ℝ)
    (hQR:Q*R=0)(hLR:L*R=G)(hG:IsUnit G.det)
    (hC:(Q+Lᵀ*L).PosDef)(v b:I→ℝ)(hv:Q*ᵥv=b):
    let q:=G⁻¹*ᵥ(L*ᵥv)
    let p:=(Q+Lᵀ*L)⁻¹*ᵥb
    p=v-R*ᵥq:=by
  intro q p
  let w:=v-R*ᵥq
  have hL:L*ᵥw=0:=by
    unfold w q
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hLR,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec,sub_self]
  have hQ:Q*ᵥw=b:=by
    unfold w
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hQR,Matrix.zero_mulVec,sub_zero,hv]
  have hW:(Q+Lᵀ*L)*ᵥw=b:=by
    rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,hL,Matrix.mulVec_zero,add_zero,hQ]
  have hi:IsUnit (Q+Lᵀ*L).det:=(Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hw:=congrArg (fun a=>(Q+Lᵀ*L)⁻¹*ᵥa) hW
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,Matrix.one_mulVec] at hw
  exact hw.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeStationaryGaugeRepresentative432
