import YM.CF.Lattice.Slow
/-! The SU(2) port's constant invariant real pairing makes original
skewError of all Wilson shifts and of the spectral projector exactly
zero. This is stronger than the variable reference 1/3 bound. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators Kronecker
noncomputable section
set_option maxHeartbeats 700000

theorem actualPortExactHopPair432(N:Side)(cut:Site N)(U:Bkg N)(v:Site N→Vect)(i:Axis):
    shift matter U cut i*Cfield v=Cfield v*cc (shift matter U cut i):=by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  unfold Cfield shift
  rw [jump_cc,jump_mul,jump_mul,Equiv.refl_trans,Equiv.trans_refl,←jump_sub]
  apply jump_bound _ _ le_rfl
  intro x
  let y:=v (x+step i)
  let g:=U (x,i)
  let J:=hop matter U cut i x
  change ‖hop matter U cut i x*localPair y-localPair (v x)*cc J‖≤0
  rw [hop_mult]
  change ‖localPair (turn g y)*cc J-localPair (v x)*cc J‖≤0
  rw [show localPair (turn g y)=localPair (v x) from rfl,sub_self,norm_zero]

theorem actualPortNativeProjectionPairExact432(N:Side)(cut:Site N)(U:Bkg N)(v:Site N→Vect)
    (hv:∀x,‖v x‖=1)(hp:PlaqBound matter U (1/60)):
    let P:=projector (frame matter U cut).H
    P*Cfield v=Cfield v*cc P:=by
  intro P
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
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply ((band _ _ _ hp).antiunitary G).trans
  unfold skewError at he
  have hh:=mul_le_mul_of_nonneg_left he (show (0:ℝ)≤16400 by norm_num)
  simpa using hh
end
end Paper
#print axioms Paper.actualPortExactHopPair432
#print axioms Paper.actualPortNativeProjectionPairExact432
