import ActualPortNativeMidpointPackedMatrix432
/-! Literal signed pulled CAR letters on the same native physical
Fock space. The full packed midpoint matrix dg equals the physical
dg exactly, with both real row signs paired; no reordered source
factors or phase choice. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
def actualPortNativeMidpointPullPut432(P:ℕ)(hP:0<P)(hN:N.val=2*P)
    (i:ActualPortMidpointPackedIndex432 N P):FC (Tx N (Fin 3)):=
  actualPortMidpointSignedPhase432 N P i • put (actualPortMidpointSignedEquiv432 N P hP hN i)
def actualPortNativeMidpointPullTake432(P:ℕ)(hP:0<P)(hN:N.val=2*P)
    (i:ActualPortMidpointPackedIndex432 N P):FC (Tx N (Fin 3)):=
  actualPortMidpointSignedPhase432 N P i • takeF (actualPortMidpointSignedEquiv432 N P hP hN i)

theorem actualPortNativeMidpointPackedDg432(P:ℕ)(hP:0<P)(hN:N.val=2*P)(H:Op (Tx N (Fin 3))):
    (∑i:ActualPortMidpointPackedIndex432 N P,∑j:ActualPortMidpointPackedIndex432 N P,
      actualPortNativeMidpointPackedMatrix432 P H i j •
      (actualPortNativeMidpointPullPut432 P hP hN i*actualPortNativeMidpointPullTake432 P hP hN j))=
      dg H:=by
  let e:=actualPortMidpointSignedEquiv432 N P hP hN
  let r:=actualPortMidpointSignedPhase432 N P
  have hterm:∀i j:ActualPortMidpointPackedIndex432 N P,
      actualPortNativeMidpointPackedMatrix432 P H i j •
        (actualPortNativeMidpointPullPut432 P hP hN i*actualPortNativeMidpointPullTake432 P hP hN j)=
      H (e i) (e j) • (put (e i)*takeF (e j)):=by
    intro i j
    rw [actualPortNativeMidpointPackedSigned432 P hP hN H i j]
    unfold actualPortNativeMidpointPullPut432 actualPortNativeMidpointPullTake432
    change (r i*H (e i) (e j)*r j) • ((r i • put (e i))*(r j • takeF (e j)))=_
    rw [smul_mul_smul_comm,smul_smul]
    have h:(r i*H (e i) (e j)*r j)*(r i*r j)=H (e i) (e j):=by
      calc
        _=(r i*r i)*(r j*r j)*H (e i) (e j):=by ring
        _=_:=by rw [actualPortMidpointSignedPhaseSq432 N P i,
          actualPortMidpointSignedPhaseSq432 N P j,one_mul,one_mul]
    rw [h]
  simp_rw [hterm]
  unfold dg dyad
  apply Fintype.sum_equiv e _ _
  intro i
  apply Fintype.sum_equiv e _ _
  intro j
  rfl

end
end Paper
#print axioms Paper.actualPortNativeMidpointPackedDg432
