import OriginalActualRepairInstructionRoster851
import OriginalActualRepairInstructionOrder851
import OriginalActualRepairCyclicSymmetry851
import Mathlib.Tactic

/-! Literal finite original Repair1 read records. The complete
bounded displacement labels and auxiliary offsets have already
been generated; equality by one signed group element is impossible
at two nearby distinct lifts. The actual common order h=384 is
derived, not assumed. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

def physicalColorRecordsAgree (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(r:ℕ)
    (color:Index→Index→Fin 4)(x y:Index):Prop:=
  ∀(v:RecordDisplacement (384*r))(z:RecordBall (384*r)),
    finiteColorRead (384*r) color x v z=
      finiteColorRead (384*r) color y (signedDisplacementRead p e _ v) (signedBallEquiv p e _ z)

def physicalAuxRecordsAgree {G:Type}[Group G](p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(g:G)(r:ℕ)
    (aux:Index→G)(x y:Index):Prop:=
  ∀z:RecordBall (384^2*r),
    finiteAuxRead 384 _ aux y (signedBallEquiv p e _ z)=g*finiteAuxRead 384 _ aux x z

theorem actualFiniteRecordDistinct {G:Type}[Group G]
    (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(g:G)(t x:Index)(r:ℕ)
    (hnear:∀j,|(signedAxis p e x+t-x) j|≤(r:ℤ))
    (hne:signedAxis p e x+t≠x)
    (hId:g=1→∀v,signedAxis p e v=v)
    (color:Index→Index→Fin 4)(aux:Index→G)
    (hProper:∀v z,v≠0→(∀j,|v j|≤(384:ℤ)*(r:ℤ))→color v z≠color v (z+v)):
    ¬(physicalColorRecordsAgree p e r color x (signedAxis p e x+t) ∧
      physicalAuxRecordsAgree p e g r aux x (signedAxis p e x+t)):=by
  rintro ⟨hC,hA⟩
  apply actualNearbyDistinct p e g t x (r:ℤ) 384 (by positivity) (by decide)
  · exact hnear
  · change signedAxis p e x+t-x≠0
    exact sub_ne_zero.mpr hne
  · exact actualSignedPeriod p e _
  · exact hId
  · exact hProper
  · intro z v hz hv hnv
    let V:RecordDisplacement (384*r):=⟨⟨v,by intro j;exact_mod_cast hv j⟩,hnv⟩
    let Z:RecordBall (384*r):=⟨z-x,by intro j;exact_mod_cast hz j⟩
    have h:=hC V Z
    change color v (x+(z-x))=color (signedAxis p e v) ((signedAxis p e x+t)+signedAxis p e (z-x)) at h
    rw [map_sub] at h
    have h1:x+(z-x)=z:=by abel
    have h2:signedAxis p e x+t+(signedAxis p e z-signedAxis p e x)=signedAxis p e z+t:=by abel
    rwa [h1,h2] at h
  · intro z hz
    let Z:RecordBall (384^2*r):=⟨z-384•x,by
      intro j
      have h:=hz j
      change |z j-(384:ℤ)*x j|≤(384:ℤ)^2*(r:ℤ) at h
      exact_mod_cast h⟩
    have h:=hA Z
    change aux (384•(signedAxis p e x+t)+signedAxis p e (z-384•x))=g*aux (384•x+(z-384•x)) at h
    rw [map_sub,map_nsmul,nsmul_add] at h
    have h1:384•x+(z-384•x)=z:=by abel
    have h2:384•signedAxis p e x+384•t+(signedAxis p e z-384•signedAxis p e x)=signedAxis p e z+384•t:=by abel
    rwa [h1,h2] at h

end
end XuGap.ActualRepairInstructionOrbit851

namespace XuGap.ActualRepairColorWord851

theorem positiveCyclicWordProper (w:List Color)(h:0<C w):CProper w:=by
  by_contra hn
  rw [Cbad w hn] at h
  omega

theorem positiveCyclicLawProper (n:ℕ)(x:Words n)(h:0<cycLaw n x):CProper (List.ofFn x):=by
  apply positiveCyclicWordProper
  by_contra! he
  have hzero:C (List.ofFn x)=0:=Nat.eq_zero_of_le_zero he
  simp [cycLaw,hzero] at h

end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairInstructionOrbit851.actualFiniteRecordDistinct
#print axioms XuGap.ActualRepairColorWord851.positiveCyclicLawProper
