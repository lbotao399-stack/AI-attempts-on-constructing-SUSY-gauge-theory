import ActualPortTargetHeatQuaternionicEigenspace432
import ActualPortQuaternionicSpectralRoster432
/-! Exact actual doubled physical heat H full paired spectral roster
on the true native seam and real color matrix. Its local J is the
actual spinJ charge. Every pair spans eigenmodes and full roster
spans all physical slots, without Safe, arbitrary spectral sign or rank0.
Packed Words(4) and literal raw heat state are still separate. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {N:Side}

theorem actualPortTargetHeatFullPairedRoster432(U:Bkg (More N))(d:Site N):
    let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    ∃L:List (ActualPortLabeledEigenPair432 (Tx N (Fin 3))),
      (∀p∈L,
        p.2.1∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
        p.2.2∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
        p.2.2= -actualPortPairEucAnti432 J p.2.1 ∧
        ⟪p.2.1,p.2.1⟫_ℂ=1 ∧ ⟪p.2.2,p.2.2⟫_ℂ=1∧⟪p.2.1,p.2.2⟫_ℂ=0)∧
      L.Pairwise actualPortEigenPairCross432∧
      Submodule.span ℂ {v:ActualPortPairEuc432 (Tx N (Fin 3))|v∈actualPortEigenPairFlat432 L}=⊤:=by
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
  exact actualPortQuaternionicFullSpectralRoster432 H J hH hr hsk hJ hc

end
end Paper
#print axioms Paper.actualPortTargetHeatFullPairedRoster432
