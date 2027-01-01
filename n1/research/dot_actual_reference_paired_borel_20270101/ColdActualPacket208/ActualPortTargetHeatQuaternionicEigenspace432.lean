import ActualPortTargetHermitianPairTranspose432
import ActualPortTargetSpinJRealityOnly432
import ActualPortQuaternionicEigenspaceBasis432
/-! Actual same doubled physical (H) admits a quaternionic paired
orthonormal list spanning each literal real eigenspace. Choosing
pairs within eigenspaces is crucial; an arbitrary symplectic basis
of the whole space does not diagonalize H. The global union and
packed Words(4) source are separate. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 650000
variable {N:Side}

theorem actualPortTargetHeatQuaternionicEigenspace432(U:Bkg (More N))(d:Site N)(lam:ℝ):
    let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    ∃L:List (ActualPortPairEuc432 (Tx N (Fin 3))×ActualPortPairEuc432 (Tx N (Fin 3))),
      XuGap.ActualU2QuaternionicBasis.GoodPairs (actualPortPairEucAnti432 J)
        (Module.End.eigenspace (Matrix.toEuclideanLin H) (lam:ℂ)) L:=by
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
  exact actualPortQuaternionicEigenspaceBasis432 H J hr hsk hJ hc lam

end
end Paper
#print axioms Paper.actualPortTargetHeatQuaternionicEigenspace432
