import ActualPortQuaternionicEigenPair432
import ActualPortTargetHermitianPairTranspose432
import ActualPortTargetSpinJRealityOnly432
/-! Literal target physical real-color H has its actual local
quaternionic J=spinJ. Every genuine real eigenmode has an explicit
orthogonal nonzero partner J conjugate(v), on the same eigenvalue.
No full symplectic eigenbasis or packed generating identity inferred. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 700000
variable {N:Side}

theorem actualPortTargetSpinJReality432(N:Side):
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    cc J=J ∧ Jᵀ= -J ∧ J*J= -1:=
  actualPortTargetSpinJRealityOnly432 N

theorem actualPortTargetHeatKramersPair432(U:Bkg (More N))(d:Site N)(lam:ℝ)(x:Tx N (Fin 3)→ℂ)
    (h0:x≠0)(hx:actualPortTargetFineH432 d (actualPortNativeGaugeField432 U) *ᵥ x=(lam:ℂ) • x):
    let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    ∃y:Tx N (Fin 3)→ℂ,y≠0 ∧ H *ᵥ y=(lam:ℂ) • y ∧
      dotProduct (fun i=>star (x i)) y=0 ∧ actualPortPairConjVector432 J y= -x:=by
  intro H J
  let v:Site N→Vect:=fun _=>basisKet (0:Aux)
  have hv:∀x,‖v x‖=1:=by intro x;simp [v,basisKet]
  have hp:Hᵀ*J=J*H:=actualPortTargetHermitianPairTranspose432 U d v hv
  have hH:IsSelfAdjoint H:=(frame actualPortTargetMatrixAdjointHom432
    (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d).selfadjoint
  obtain ⟨hr,hsk,hJ⟩:=actualPortTargetSpinJReality432 N
  change cc J=J at hr
  change Jᵀ= -J at hsk
  change J*J= -1 at hJ
  have hh:cc Hᵀ=H:=by
    rw [cc,show star Hᵀ=(star H)ᵀ by ext i j;simp,transpose_transpose,hH.star_eq]
  have hc:=congrArg cc hp
  simp only [cc_mul,hr,hh] at hc
  exact actualPortPairEigenMode432 H J hr hsk hJ hc lam x h0 hx

end
end Paper
#print axioms Paper.actualPortTargetSpinJReality432
#print axioms Paper.actualPortTargetHeatKramersPair432
