import ActualPortNativeProjectionPairExact432
/-! Exact original actual SU2 constant Cfield Hermitian Wilson
intertwining, even without spectral admissibility. The existing
projection-pair proof is split before its band hypothesis. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators Kronecker
noncomputable section
set_option maxHeartbeats 700000

theorem actualPortNativeHermitianPair432(N:Side)(cut:Site N)(U:Bkg N)(v:Site N→Vect)
    (hv:∀x,‖v x‖=1):
    (frame matter U cut).H*Cfield v=Cfield v*cc (frame matter U cut).H:=by
  let W:=frame matter U cut
  let G:UNI (Tx N Slot):=⟨Cfield v,C_unit v hv⟩
  have hi(i):skewError G (W.inc i) (0+0):=by
    have ht:skewError G (W.T i) 0:=by
      unfold skewError
      rw [show W.T i*G.val=G.val*cc (W.T i) from actualPortExactHopPair432 N cut U v i,sub_self,norm_zero]
    have hx:=(skewError.one G).diff (skewError.half (ht.add ht.orth))
    rw [zero_add] at hx
    apply skewError.add hx
    exact (skewError.half (ht.diff ht.orth)).times (inter_spin v _ (spinJ_inter i)) (W.gamma_norm _)
  have hb:=(skewError.one G).neg.add (skewError.collect _ hi)
  rw [zero_add] at hb
  have he:skewError G W.H (4*(0+0)):=hb.times (inter_spin v _ spinJ_grading) W.chir_norm
  unfold skewError at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa using he) (norm_nonneg _)

theorem actualPortNativeHermitianPairTranspose432(N:Side)(cut:Site N)(U:Bkg N)(v:Site N→Vect)
    (hv:∀x,‖v x‖=1):
    (frame matter U cut).Hᵀ*Cfield v=Cfield v*(frame matter U cut).H:=by
  have hpair:cc SU.Pair.pairing=SU.Pair.pairing:=by rw [cc,SU.Pair.pairing_star,SU.Pair.pairing_trans]
  have hfield:cc (Cfield v)=Cfield v:=by
    unfold Cfield
    rw [jump_cc]
    congr 1
    funext i
    unfold localPair SU.Pair.fullM SU.Pair.pairM
    rw [op_cc_kron,spinJ_real,op_cc_kron,cc_one,hpair]
  have h:=congrArg cc (actualPortNativeHermitianPair432 N cut U v hv)
  have hs:cc (frame matter U cut).H=(frame matter U cut).Hᵀ:=by
    rw [cc,(frame matter U cut).selfadjoint.star_eq]
  simp only [cc_mul,cc_cc,hfield] at h
  rw [hs] at h
  exact h

end
end Paper
#print axioms Paper.actualPortNativeHermitianPair432
#print axioms Paper.actualPortNativeHermitianPairTranspose432
