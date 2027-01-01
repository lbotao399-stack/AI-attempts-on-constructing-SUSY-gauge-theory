import ActualOldNativeAffineSignedCenteredOffset432
import ActualOldNativeAffineSignedWeakGauge432
import OriginalActualReplicaStraightRebound851
/-! Literal crossing predicate in the actual AffineChannel. Positive
stored link crosses exactly at the right centered offset; negative
stored predecessor crosses exactly when the original next offset is
the left centered offset. Works at M=1 (periodic parent endpoints
can coincide, which never defines the crossing predicate). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualReplicaStraight851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeAffineCrossesOffset432(L:ℕ)(hL:0<L)(hOdd:L%2=1)(x:Site n)(i:Fin 4):
    crosses L x i↔actualOldNativeCenteredOffset432 L x i=(((L-1)/2:ℕ):ℤ):=by
  let a:ℕ:=(coord x i).val+(L-1)/2
  have hr:=Nat.mod_lt a hL
  have hc:2*((L-1)/2)=L-1:=by omega
  unfold crosses actualOldNativeCenteredOffset432
  change L∣a+1↔((a%L:ℕ):ℤ)-(((L-1)/2:ℕ):ℤ)=(((L-1)/2:ℕ):ℤ)
  have hm:(a+1)%L=(a%L+1)%L:=by
    calc
      _=(1+a)%L:=by rw [Nat.add_comm]
      _=(1+a%L)%L:=(Nat.add_mod_mod _ _ _).symm
      _=_:=by rw [Nat.add_comm]
  rw [Nat.dvd_iff_mod_eq_zero,hm]
  constructor
  · intro hz
    have hv:a%L+1=L:=by
      by_contra hne
      have hlt:a%L+1<L:=by omega
      rw [Nat.mod_eq_of_lt hlt] at hz
      omega
    omega
  · intro he
    have hv:a%L+1=L:=by omega
    rw [hv,Nat.mod_self]

theorem actualOldNativeAffineCrossesNextOffset432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(i:Fin 4):
    crosses L x i↔actualOldNativeCenteredOffset432 L (advance x i) i= -(((L-1)/2:ℕ):ℤ):=by
  unfold crosses actualOldNativeCenteredOffset432
  rw [coordAdvance,if_pos rfl]
  have hv:(coord x i+1).val=((coord x i).val+1)%n:=by
    simp [Fin.val_add,Nat.add_mod_mod]
  rw [hv]
  let a:ℕ:=(coord x i).val+1
  let d:ℕ:=(L-1)/2
  have hm:(a%n+d)%L=(a+d)%L:=by
    rw [hn,Nat.add_mod (a%(L*m)) d L,Nat.mod_mul_right_mod,←Nat.add_mod a d L]
  change L∣(coord x i).val+(L-1)/2+1↔(((a%n+d)%L:ℕ):ℤ)-(((L-1)/2:ℕ):ℤ)= -(((L-1)/2:ℕ):ℤ)
  rw [hm,show (coord x i).val+(L-1)/2+1=a+d by dsimp [a,d];omega,
    Nat.dvd_iff_mod_eq_zero]
  omega

theorem actualOldNativeAffineReplicaCrossPos432(L:ℕ)(hL:0<L)(hOdd:L%2=1)(hn:n=L*m)
    (h:H)(x:Site n)(i:Fin 4)(hi:h.2 i=true):
    crosses L (actualOldNativeAffineSignedSite432 h x) (h.1 i)↔crosses L x i:=by
  rw [actualOldNativeAffineCrossesOffset432 L hL hOdd,
    actualOldNativeAffineCrossesOffset432 L hL hOdd,
    actualOldNativeAffineSignedCenteredOffset432 L hOdd hL hn h x i]
  simp [hi]

theorem actualOldNativeAffineReplicaCrossNeg432(L:ℕ)(hL:0<L)(hOdd:L%2=1)(hn:n=L*m)
    (h:H)(x:Site n)(i:Fin 4)(hi:h.2 i=false):
    crosses L (retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i)) (h.1 i)↔crosses L x i:=by
  have he:actualOldNativeAffineSignedSite432 h (advance x i)=
      retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i):=by
    simpa [hi] using actualOldNativeAffineSignedSiteAdvance432 h x i
  rw [←he,actualOldNativeAffineCrossesOffset432 L hL hOdd,
    actualOldNativeAffineCrossesNextOffset432 L hL hn,
    actualOldNativeAffineSignedCenteredOffset432 L hOdd hL hn h (advance x i) i]
  simp only [hi,Bool.false_eq_true,if_false]
  omega

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineCrossesOffset432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineCrossesNextOffset432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineReplicaCrossPos432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineReplicaCrossNeg432
