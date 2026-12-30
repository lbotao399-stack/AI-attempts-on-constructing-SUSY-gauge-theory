import OriginalActualReplicaPlaquette851
import Mathlib.Tactic

/-! Exact native straight L-edge replica route, including a crossing
of the fine periodic seam inside the centered cell. The crossing
position is the actual centered remainder. -/
namespace XuGap.ActualReplicaStraight851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualReplicaParent851 ActualReplicaPlaquette851 ActualNativePathEdit948
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def straightEnd (x:Site n)(j:Fin 4)(k:ℕ):Site n:=
  endSigned x (List.replicate k (.inl j))

theorem straightEnd_succ (x:Site n)(j:Fin 4)(k:ℕ):
    straightEnd x j (k+1)=advance (straightEnd x j k) j:=by
  unfold straightEnd
  rw [List.replicate_succ',endSigned_append]
  rfl

theorem straightEndCoord (x:Site n)(j i:Fin 4)(k:ℕ):
    coord (straightEnd x j k) i =
      if j=i then coord x i+(Fin.ofNat n k) else coord x i:=by
  induction k with
  | zero=>by_cases h:j=i <;> simp [straightEnd,endSigned,h]
  | succ k ih=>
    rw [straightEnd_succ,coordAdvance,ih]
    by_cases h:j=i
    · simp only [h,if_true,add_assoc]
      congr 1
      apply Fin.ext
      change (k%n+1%n)%n=(k+1)%n
      exact (Nat.add_mod k 1 n).symm
    · simp [h]

omit [NeZero m] in
theorem straightCross (L:ℕ)(hn:n=L*m)(x:Site n)(j:Fin 4)(k:ℕ):
    crosses L (straightEnd x j k) j ↔
      L ∣ (coord x j).val+(L-1)/2+k+1:=by
  unfold crosses
  rw [straightEndCoord,if_pos rfl]
  have hv:(coord x j+(Fin.ofNat n k)).val=((coord x j).val+k)%n:=by
    simp [Fin.val_add,Nat.add_mod_mod]
  rw [hv,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  let a:ℕ:=(coord x j).val+k
  let c:ℕ:=(L-1)/2+1
  have he:(coord x j).val+(L-1)/2+k+1=a+c:=by dsimp [a,c]; omega
  rw [he]
  change (a%n+(L-1)/2+1)%L=0 ↔ _
  rw [show a%n=a%(L*m) by rw [←hn]]
  rw [show a%(L*m)+(L-1)/2+1=a%(L*m)+c by dsimp [c]; omega]
  have hm : (a%(L*m)+c)%L=(a+c)%L:=by
    rw [Nat.add_mod (a%(L*m)) c L,Nat.mod_mul_right_mod,←Nat.add_mod a c L]
  rw [hm]

omit [NeZero m] in
theorem straightCrossUnique (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)(k:ℕ)
    (hk:k<L):
    crosses L (straightEnd x j k) j ↔ k=L-1-((coord x j).val+(L-1)/2)%L:=by
  rw [straightCross L hn]
  let a:ℕ:=(coord x j).val+(L-1)/2
  change L∣a+k+1 ↔ k=L-1-a%L
  rw [Nat.dvd_iff_mod_eq_zero]
  have hr:=Nat.mod_lt a hL
  have hd : (a+k+1)%L=(a%L+k+1)%L:=by
    calc
      _=((k+1)+a)%L:=by congr 1; omega
      _=((k+1)+a%L)%L:=(Nat.add_mod_mod _ _ _).symm
      _=_:=by congr 1; omega
  rw [hd]
  have hlow:0<a%L+k+1:=by omega
  have hhigh:a%L+k+1<2*L:=by omega
  by_cases hle:a%L+k+1<L
  · rw [Nat.mod_eq_of_lt hle]
    omega
  · have he:(a%L+k+1)%L=a%L+k+1-L:=by
      calc
        _=((a%L+k+1-L)+L)%L:=by congr 1; omega
        _=(a%L+k+1-L)%L:=Nat.add_mod_right _ _
        _=_:=Nat.mod_eq_of_lt (by omega)
    rw [he]
    omega

theorem straightParentBefore (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)
    (k:ℕ)(hk:k≤L-1-((coord x j).val+(L-1)/2)%L):
    physicalParent (m:=m) L (straightEnd x j k)=physicalParent L x:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [straightEnd_succ,physicalParentAdvance L hn]
    have hkL:k<L:=by omega
    have hg:¬crosses L (straightEnd x j k) j:=by
      rw [straightCrossUnique L hL hn x j k hkL]
      omega
    rw [if_neg hg,ih (by omega)]

theorem straightProduct_succ (R:Config n)(x:Site n)(j:Fin 4)(k:ℕ):
    signedTransport R x (List.replicate (k+1) (.inl j))=
      signedTransport R x (List.replicate k (.inl j))*R (straightEnd x j k,j):=by
  rw [List.replicate_succ',signedTransport_append]
  simp [signedTransport,stepUnit,straightEnd]

theorem actualReplicaStraight (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config m)(x:Site n)(j:Fin 4):
    signedTransport (centeredReplica L U) x (List.replicate L (.inl j))=
      U (physicalParent L x,j):=by
  classical
  let k0:=L-1-((coord x j).val+(L-1)/2)%L
  have hk0:k0<L:=by dsimp [k0]; omega
  have hprod (k:ℕ)(hk:k≤L):
      signedTransport (centeredReplica L U) x (List.replicate k (.inl j))=
        if k0<k then U (physicalParent L x,j) else 1:=by
    induction k with
    | zero=>simp [signedTransport]
    | succ k ih=>
      rw [straightProduct_succ,ih (by omega)]
      unfold centeredReplica
      simp only [straightCrossUnique L hL hn x j k (by omega)]
      change (if k0<k then U (physicalParent L x,j) else 1)*
        (if k=k0 then U (physicalParent L (straightEnd x j k),j) else 1)=_
      by_cases he:k=k0
      · subst k
        rw [straightParentBefore L hL hn x j k0 (by rfl)]
        simp
      · by_cases hl:k0<k
        · simp [hl,he,show k0<k+1 by omega]
        · simp [hl,he,show ¬k0<k+1 by omega]
  simpa [hk0] using hprod L le_rfl

end
end XuGap.ActualReplicaStraight851
#print axioms XuGap.ActualReplicaStraight851.straightCrossUnique
#print axioms XuGap.ActualReplicaStraight851.straightParentBefore
#print axioms XuGap.ActualReplicaStraight851.actualReplicaStraight
