import ActualPortNativeMidpointSignedBasis432
import YM.CF.Fock.Semig
/-! Original physical midpoint packed matrix entries in native
coordinates: actual reflected half uses literal temporal R, other
half identity. Exact signed physical equivalence removes the spin
sum and preserves the literal underlying H. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset NormedSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}
abbrev ActualPortMidpointPackedIndex432(N:Side)(P:ℕ):=Bool×ActualPortMidpointHalfRow432 N P
def actualPortNativeMidpointPackedMatrix432(P:ℕ)(H:Op (Tx N (Fin 3))):
    Op (ActualPortMidpointPackedIndex432 N P):=fun i j=>
  if i.1 then
    if j.1 then
      ∑s:SpinIdx,∑t:SpinIdx,star (actualPortMidpointR432 s i.2.2.1)*
        H (actualPortMidpointReflect432 N i.2.1.val,s,i.2.2.2)
          (actualPortMidpointReflect432 N j.2.1.val,t,j.2.2.2)*
          actualPortMidpointR432 t j.2.2.1
    else
      ∑s:SpinIdx,star (actualPortMidpointR432 s i.2.2.1)*
        H (actualPortMidpointReflect432 N i.2.1.val,s,i.2.2.2)
          (j.2.1.val,j.2.2.1,j.2.2.2)
  else if j.1 then
    ∑t:SpinIdx,H (i.2.1.val,i.2.2.1,i.2.2.2)
      (actualPortMidpointReflect432 N j.2.1.val,t,j.2.2.2)*
      actualPortMidpointR432 t j.2.2.1
  else H (i.2.1.val,i.2.2.1,i.2.2.2) (j.2.1.val,j.2.2.1,j.2.2.2)

theorem actualPortNativeMidpointPackedSigned432(P:ℕ)(hP:0<P)(hN:N.val=2*P)
    (H:Op (Tx N (Fin 3)))(i j:ActualPortMidpointPackedIndex432 N P):
    actualPortNativeMidpointPackedMatrix432 P H i j=
      actualPortMidpointSignedPhase432 N P i*
      H (actualPortMidpointSignedEquiv432 N P hP hN i)
        (actualPortMidpointSignedEquiv432 N P hP hN j)*
        actualPortMidpointSignedPhase432 N P j:=by
  rcases i with ⟨b,p,s,a⟩
  rcases j with ⟨c,q,t,d⟩
  cases b <;> cases c
  all_goals
    simp [actualPortNativeMidpointPackedMatrix432,actualPortMidpointSignedPhase432,
      actualPortMidpointSignedEquiv432,actualPortMidpointSiteEquiv432,actualPortMidpointRSigned432,
      actualPortMidpointSpinSign432,Finset.sum_ite_eq',mul_assoc,apply_ite (starRingEnd ℂ)]
end
end Paper
#print axioms Paper.actualPortNativeMidpointPackedSigned432
