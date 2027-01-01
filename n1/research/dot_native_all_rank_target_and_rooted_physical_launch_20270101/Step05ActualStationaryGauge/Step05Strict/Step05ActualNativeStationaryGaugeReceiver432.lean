import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Finite exact stationary completion. The true scalar P2
quadratic form and gauge incidence give the same physical saddle
and L gauge condition, not an unrelated inverse solution. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I J K:Type}[Fintype I][Fintype J][Fintype K][DecidableEq I][DecidableEq J][DecidableEq K]

theorem rawTopNativeStationaryGaugeReceiver432(Q:Matrix I I ℝ)(L:Matrix J I ℝ)(R:Matrix I J ℝ)
    (G:Matrix J J ℝ)(D:Matrix K I ℝ)(κ:ℝ)(β:K→ℝ)
    (hQ:Q.IsSymm)(hqr:Q*R=0)(hDr:D*R=0)(hLR:L*R=G)(hG:IsUnit G.det)
    (hC:(Q+Lᵀ*L).PosDef):
    let p:=(Q+Lᵀ*L)⁻¹*ᵥ(κ • (Dᵀ*ᵥβ))
    (Q*ᵥp=κ • (Dᵀ*ᵥβ))∧L*ᵥp=0:=by
  intro p
  have hCdet:IsUnit (Q+Lᵀ*L).det:=(isUnit_iff_isUnit_det _).mp hC.isUnit
  have hp:(Q+Lᵀ*L)*ᵥp=κ • (Dᵀ*ᵥβ):=by
    unfold p
    rw [mulVec_mulVec,mul_nonsing_inv _ hCdet,one_mulVec]
  have hRQ:Rᵀ*Q=0:=by
    have hh:=congrArg Matrix.transpose hqr
    simpa [hQ.eq] using hh
  have hRD:Rᵀ*Dᵀ=0:=by
    have hh:=congrArg Matrix.transpose hDr
    simpa using hh
  have hRG:Rᵀ*Lᵀ=Gᵀ:=by
    simpa using congrArg Matrix.transpose hLR
  have hGp:Gᵀ*ᵥ(L*ᵥp)=0:=by
    have hleft:Rᵀ*ᵥ((Q+Lᵀ*L)*ᵥp)=Gᵀ*ᵥ(L*ᵥp):=by
      rw [mulVec_mulVec,Matrix.mul_add,←Matrix.mul_assoc,hRQ,hRG,zero_add]
      exact (mulVec_mulVec _ _ _).symm
    have hright:Rᵀ*ᵥ(κ • (Dᵀ*ᵥβ))=0:=by
      rw [mulVec_smul,mulVec_mulVec,hRD,zero_mulVec,smul_zero]
    exact hleft.symm.trans ((congrArg (fun v=>Rᵀ*ᵥv) hp).trans hright)
  have hGt:IsUnit Gᵀ.det:=by simpa [det_transpose] using hG
  have hL:L*ᵥp=0:=by
    have hh:=congrArg (fun v=>Gᵀ⁻¹*ᵥv) hGp
    rwa [mulVec_mulVec,nonsing_inv_mul _ hGt,one_mulVec,mulVec_zero] at hh
  refine ⟨?_,hL⟩
  rw [add_mulVec,←mulVec_mulVec,hL,mulVec_zero,add_zero] at hp
  exact hp

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeStationaryGaugeReceiver432
