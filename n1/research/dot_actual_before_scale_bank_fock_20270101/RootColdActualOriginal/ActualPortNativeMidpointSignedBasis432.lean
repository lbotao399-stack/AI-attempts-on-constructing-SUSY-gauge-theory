import ActualPortTargetMirrorGeometry432
import YM.CF.Lattice.Cliff
/-! Literal midpoint signed physical carrier from actual packed source
ActualMidpointCarrier / ActualMidpointSignedBasis at main12304d6b.
The actual native time reflection x3→−x3−1 and temporal R=γ3Γ
are used, no dense arbitrary spin transform or multiplicity. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 950000
def actualPortMidpointR432:Op SpinIdx:=gammaOp 3*grading
def actualPortMidpointSpinSwap432:SpinIdx≃SpinIdx:=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)
def actualPortMidpointSpinSign432(s:SpinIdx):ℂ:=if s.val<2 then 1 else -1
theorem actualPortMidpointRSigned432(i j:SpinIdx):
    actualPortMidpointR432 i j=if i=actualPortMidpointSpinSwap432 j then actualPortMidpointSpinSign432 j else 0:=by
  fin_cases i <;> fin_cases j <;>
    simp [actualPortMidpointR432,gammaOp,grading,Matrix.mul_apply,Fin.sum_univ_four,
      actualPortMidpointSpinSwap432,actualPortMidpointSpinSign432,Equiv.swap_apply_def]
theorem actualPortMidpointSpinOcc432(s:SpinIdx):
    decide ((actualPortMidpointSpinSwap432 s).val<2)= !(decide (s.val<2)):=by
  fin_cases s <;> decide
def actualPortMidpointReflect432(N:Side)(x:Site N):Site N:=
  Function.update x 3 (-1-x 3)
theorem actualPortMidpointReflectTwice432(N:Side)(x:Site N):
    actualPortMidpointReflect432 N (actualPortMidpointReflect432 N x)=x:=by
  funext i
  by_cases h:i=3
  · subst i;simp [actualPortMidpointReflect432]
  · simp [actualPortMidpointReflect432,Function.update_of_ne h]
theorem actualPortMidpointReflectOriginal432(N:Side)(x:Site N):
    actualPortMidpointReflect432 N x=YM.CF.Fixed.partnerSite N 3 x:=
  (actualPortTargetMirrorMatter432 N 3 x).symm
theorem actualPortMidpointReflectVal432(N:Side)(hN:N.val≠1)(z:ZMod N.val):
    (-1-z).val=N.val-1-z.val:=by
  have ht:=ZMod.val_lt z
  have he:-1-z=-(z+1):=by abel
  rw [he,ZMod.neg_val]
  have hz:(z+1).val=(z.val+1)%N.val:=by rw [ZMod.val_add,ZMod.val_one'' hN]
  by_cases h:z.val+1<N.val
  · rw [Nat.mod_eq_of_lt h] at hz
    have hnz:z+1≠0:=by intro h0;rw [h0,ZMod.val_zero] at hz;omega
    rw [if_neg hnz,hz]
    omega
  · have he':z.val+1=N.val:=by omega
    rw [he',Nat.mod_self] at hz
    rw [if_pos ((ZMod.val_eq_zero _).mp hz)]
    omega
theorem actualPortMidpointReflectHalf432(N:Side)(P:ℕ)(hP:0<P)(hN:N.val=2*P)(x:Site N):
    (actualPortMidpointReflect432 N x 3).val<P ↔ ¬(x 3).val<P:=by
  have hn:N.val≠1:=by omega
  rw [show actualPortMidpointReflect432 N x 3= -1-x 3 by simp [actualPortMidpointReflect432],
    actualPortMidpointReflectVal432 N hn]
  have :=ZMod.val_lt (x 3)
  omega

abbrev ActualPortMidpointHalfSite432(N:Side)(P:ℕ):= {x:Site N //(x 3).val<P}
abbrev ActualPortMidpointHalfRow432(N:Side)(P:ℕ):=ActualPortMidpointHalfSite432 N P×SpinIdx×Fin 3
def actualPortMidpointSiteEquiv432(N:Side)(P:ℕ)(hP:0<P)(hN:N.val=2*P):
    Bool×ActualPortMidpointHalfSite432 N P≃Site N where
  toFun x:=if x.1 then actualPortMidpointReflect432 N x.2.val else x.2.val
  invFun x:=if h:(x 3).val<P then (false,⟨x,h⟩)
    else (true,⟨actualPortMidpointReflect432 N x,(actualPortMidpointReflectHalf432 N P hP hN x).mpr h⟩)
  left_inv:=by
    rintro ⟨b,p⟩
    cases b
    · simp [p.property]
    · have h:¬((actualPortMidpointReflect432 N p.val 3).val<P):=by
        intro hh;exact (actualPortMidpointReflectHalf432 N P hP hN p.val).mp hh p.property
      simp [h,actualPortMidpointReflectTwice432]
  right_inv:=by
    intro x
    by_cases h:(x 3).val<P
    · simp [h]
    · simp [h,actualPortMidpointReflectTwice432]

def actualPortMidpointSignedEquiv432(N:Side)(P:ℕ)(hP:0<P)(hN:N.val=2*P):
    Bool×ActualPortMidpointHalfRow432 N P≃Tx N (Fin 3) where
  toFun x:=(actualPortMidpointSiteEquiv432 N P hP hN (x.1,x.2.1),
    (if x.1 then actualPortMidpointSpinSwap432 x.2.2.1 else x.2.2.1),x.2.2.2)
  invFun x:=let y:=(actualPortMidpointSiteEquiv432 N P hP hN).symm x.1
    (y.1,y.2,(if y.1 then actualPortMidpointSpinSwap432.symm x.2.1 else x.2.1),x.2.2)
  left_inv:=by
    rintro ⟨b,p,s,a⟩
    cases b <;> simp
  right_inv:=by
    rintro ⟨x,s,a⟩
    have he : (actualPortMidpointSiteEquiv432 N P hP hN)
      (((actualPortMidpointSiteEquiv432 N P hP hN).symm x).1,
       ((actualPortMidpointSiteEquiv432 N P hP hN).symm x).2) = x :=
      (actualPortMidpointSiteEquiv432 N P hP hN).apply_symm_apply x
    cases h : ((actualPortMidpointSiteEquiv432 N P hP hN).symm x).1 <;>
      simp [h] <;> simpa only [h] using he

def actualPortMidpointSignedPhase432(N:Side)(P:ℕ)(x:Bool×ActualPortMidpointHalfRow432 N P):ℂ:=
  if x.1 then actualPortMidpointSpinSign432 x.2.2.1 else 1
theorem actualPortMidpointSignedPhaseSq432(N:Side)(P:ℕ)(x:Bool×ActualPortMidpointHalfRow432 N P):
    actualPortMidpointSignedPhase432 N P x*actualPortMidpointSignedPhase432 N P x=1:=by
  rcases x with ⟨b,p,s,a⟩
  cases b <;> simp [actualPortMidpointSignedPhase432,actualPortMidpointSpinSign432] <;> split_ifs <;> norm_num

theorem actualPortMidpointSignedOcc432(N:Side)(P:ℕ)(hP:0<P)(hN:N.val=2*P)
    (x:Bool×ActualPortMidpointHalfRow432 N P):
    decide (((actualPortMidpointSignedEquiv432 N P hP hN) x).2.1.val<2)=
      if x.1 then !(decide (x.2.2.1.val<2)) else decide (x.2.2.1.val<2):=by
  rcases x with ⟨b,p,s,a⟩
  cases b
  · rfl
  · exact actualPortMidpointSpinOcc432 s

end
end Paper
#print axioms Paper.actualPortMidpointRSigned432
#print axioms Paper.actualPortMidpointReflectOriginal432
#print axioms Paper.actualPortMidpointReflectHalf432
#print axioms Paper.actualPortMidpointSignedOcc432
