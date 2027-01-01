import ActualPortTargetHermitianPairTranspose432
import ActualPortTargetSpinJRealityOnly432
/-! Genuine actual doubled physical H and J on the selected AP cut:
all exact quaternionic data in one native theorem, before any
chosen spectral roster. No Safe or spectral-gap premise. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 750000
variable {N:Side}
theorem actualPortTargetHeatQuaternionicData432(U:Bkg (More N))(d:Site N):
    let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    IsSelfAdjoint H ∧ cc J=J ∧ Jᵀ= -J ∧ J*J= -1 ∧ H*J=J*cc H:=by
  intro H J
  let v:Site N→Vect:=fun _=>basisKet (0:Aux)
  have hv:∀x,‖v x‖=1:=by intro x;simp [v,basisKet]
  have hp:Hᵀ*J=J*H:=actualPortTargetHermitianPairTranspose432 U d v hv
  have hH:IsSelfAdjoint H:=(frame actualPortTargetMatrixAdjointHom432
    (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).selfadjoint
  obtain ⟨hr,hsk,hJ⟩:=actualPortTargetSpinJRealityOnly432 N
  change cc J=J at hr
  change Jᵀ= -J at hsk
  change J*J= -1 at hJ
  have hh:cc Hᵀ=H:=by
    rw [cc,show star Hᵀ=(star H)ᵀ by ext i j;simp,transpose_transpose,hH.star_eq]
  have hc:=congrArg cc hp
  simp only [cc_mul,hr,hh] at hc
  exact ⟨hH,hr,hsk,hJ,hc⟩
end
end Paper
#print axioms Paper.actualPortTargetHeatQuaternionicData432
