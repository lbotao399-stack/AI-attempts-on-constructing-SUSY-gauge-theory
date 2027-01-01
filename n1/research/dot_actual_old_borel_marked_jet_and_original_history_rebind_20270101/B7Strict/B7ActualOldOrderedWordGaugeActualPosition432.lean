import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Data.Fintype.EquivFin

/-! Actual valid orderedWord positions: all ordered source slots and all
two slots of every pair. No wrapped or missing determinant position. -/
noncomputable section
namespace B7ActualOldOrderedWordGauge

def position (N k r:ℕ)(h:k+2*r=N):Fin k⊕(Fin r×Fin 2)→Fin N
  | .inl j=>⟨j.val, by have:=j.isLt;omega⟩
  | .inr (j,t)=>⟨k+2*j.val+t.val,by have:=j.isLt;have:=t.isLt;omega⟩

theorem position_inj (N k r:ℕ)(h:k+2*r=N):Function.Injective (position N k r h):=by
  intro a b hab
  have hh:=congrArg Fin.val hab
  rcases a with a|⟨a,t⟩ <;> rcases b with b|⟨b,s⟩
  · simp only [position] at hh
    exact congrArg Sum.inl (Fin.ext hh)
  · simp only [position] at hh
    have:=a.isLt
    omega
  · simp only [position] at hh
    have:=b.isLt
    omega
  · simp only [position] at hh
    have ht:=t.isLt
    have hs:=s.isLt
    have hj:a=b:=Fin.ext (by omega)
    have ht':t=s:=Fin.ext (by omega)
    simp [hj,ht']

def positionInv (N k r:ℕ)(h:k+2*r=N)(i:Fin N):Fin k⊕(Fin r×Fin 2):=
  if g:i.val<k then .inl ⟨i.val,g⟩ else
    .inr (⟨(i.val-k)/2,by have:=i.isLt;omega⟩,
      ⟨(i.val-k)%2,by omega⟩)

theorem position_inv (N k r:ℕ)(h:k+2*r=N)(i:Fin N):
    position N k r h (positionInv N k r h i)=i:=by
  unfold positionInv
  split
  · apply Fin.ext
    rfl
  · apply Fin.ext
    simp only [position]
    omega

def positionEquiv (N k r:ℕ)(h:k+2*r=N):Fin k⊕(Fin r×Fin 2)≃Fin N:=
  Equiv.ofBijective (position N k r h)
    ⟨position_inj N k r h,fun i=>⟨positionInv N k r h i,position_inv N k r h i⟩⟩

theorem position_source (N k r:ℕ)(h:k+2*r=N)(hn:N≠0)(j:Fin k):
    positionEquiv N k r h (.inl j)=⟨j.val%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:=by
  apply Fin.ext
  have hj:=j.isLt
  change j.val=j.val%N
  rw [Nat.mod_eq_of_lt (by omega)]

theorem position_pair (N k r:ℕ)(h:k+2*r=N)(hn:N≠0)(j:Fin r)(t:Fin 2):
    positionEquiv N k r h (.inr (j,t))=
      ⟨(k+2*j.val+t.val)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:=by
  apply Fin.ext
  have hj:=j.isLt
  have ht:=t.isLt
  change k+2*j.val+t.val=(k+2*j.val+t.val)%N
  rw [Nat.mod_eq_of_lt (by omega)]

end B7ActualOldOrderedWordGauge
#print axioms B7ActualOldOrderedWordGauge.positionEquiv
#print axioms B7ActualOldOrderedWordGauge.position_source
#print axioms B7ActualOldOrderedWordGauge.position_pair
