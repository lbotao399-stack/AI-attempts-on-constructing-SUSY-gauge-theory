import ActualOldNativeFineCenterCore432
import ActualOldNativeCurvatureAdjointCore432
import ActualOldNativeSelectorDistanceCore432
import ActualOldReplicaCoordAdvanceCore432

/-! Exact missing original literal centeredReplica declarations
from OriginalActualReplicaParent851 and OriginalActualReplicaPlaquette851.
Same defs as B7 actual old copied field. No approximate copy. -/
set_option maxHeartbeats 150000
namespace XuGap.ActualReplicaParent851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def crosses (L:ℕ)(x:Site n)(j:Fin 4):Prop:=
  L ∣ (coord x j).val+(L-1)/2+1
instance crossesDecidable (L:ℕ)(x:Site n)(j:Fin 4):Decidable (crosses L x j):=by
  unfold crosses
  infer_instance
theorem actualOldNativeCopyQuotientSeam432 (L m a c:ℕ):
    ((a%(L*m)+c)/L)%m=((a+c)/L)%m:=by
  calc
    _=((a%(L*m)+c)%(L*m))/L:=(Nat.mod_mul_right_div_self _ _ _).symm
    _=((a+c)%(L*m))/L:=by rw [Nat.add_comm (a%(L*m)) c,Nat.add_mod_mod,Nat.add_comm c a]
    _=_:=Nat.mod_mul_right_div_self _ _ _

omit [NeZero m] in
theorem actualOldNativeCopyParentAdvance432 (L:ℕ)(hn:n=L*m)(x:Site n)(j i:Fin 4):
    nativeCenteredParent (m:=m) L (advance x j) i =
      nativeCenteredParent (m:=m) L x i+(if j=i ∧ crosses L x j then 1 else 0):=by
  classical
  unfold nativeCenteredParent
  rw [coordAdvance]
  by_cases he:j=i
  · subst i
    simp only [if_true,true_and]
    let a:ℕ:=(coord x j).val
    let c:ℕ:=(L-1)/2
    have hseam : (((a+1)%n+c)/L)%m=((a+c+1)/L)%m:=by
      rw [hn,actualOldNativeCopyQuotientSeam432]
      congr 2
      omega
    have hv:(coord x j+1).val=(a+1)%n:=by simp [Fin.val_add,a]
    rw [hv]
    change (((((a+1)%n+c)/L:ℕ):ZMod m)) =
      (((a+c)/L:ℕ):ZMod m)+(if L∣a+c+1 then 1 else 0)
    rw [←ZMod.natCast_mod _ m,hseam,ZMod.natCast_mod,Nat.succ_div]
    by_cases h:L∣a+c+1 <;> simp [h]
  · simp [he]
end
end XuGap.ActualReplicaParent851
namespace XuGap.ActualReplicaPlaquette851
open ActualFiniteSU2OverlapU01 ActualReplicaParent851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def centeredReplica (L:ℕ)(U:Config m):Config n:=
  fun e=>if crosses L e.1 e.2 then U (physicalParent L e.1,e.2) else 1
theorem actualOldNativeCopyPhysicalParentAdvance432 (L:ℕ)(hn:n=L*m)(x:Site n)(j:Fin 4):
    physicalParent (m:=m) L (advance x j)=
      if crosses L x j then advance (physicalParent (m:=m) L x) j
      else physicalParent (m:=m) L x:=by
  classical
  apply siteCoordInjective
  intro i
  have hp:=actualOldNativeCopyParentAdvance432 (m:=m) L hn x j i
  unfold physicalParent
  rw [fromNativeSiteCoord,hp]
  by_cases h:crosses L x j
  · simp only [h,if_true,and_true,coordAdvance]
    by_cases he:j=i
    · simp [he,fromNativeSiteCoord,Fin.val_add,ZMod.natCast_mod]
    · simp [he,fromNativeSiteCoord]
  · simp [h,fromNativeSiteCoord]
end
end XuGap.ActualReplicaPlaquette851

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCurvatureChord851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeCopyCommonFrame432(L:ℕ)(hNM:N.val=L*M.val)(V:Config M.val)
    (g:XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2)(e:Link N.val):
    g (physicalParent L e.1)*centeredReplica (n:=N.val) L V e*(g (physicalParent L (advance e.1 e.2)))⁻¹=
      centeredReplica (n:=N.val) L (fun f=>g f.1*V f*(g (advance f.1 f.2))⁻¹) e:=by
  unfold centeredReplica
  rw [actualOldNativeCopyPhysicalParentAdvance432 L hNM]
  by_cases he:crosses L e.1 e.2 <;> simp [he]

theorem actualOldNativeCopyWeakFromCoarseBall432(L:ℕ)(V:Config M.val)(q:NativeSite M.val)(D:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hV:∀e:Link M.val,nativeSupDist q (toNativeSite e.1)≤D→chord (V e)≤δ)
    (e:Link N.val)(he:nativeSupDist q (nativeCenteredParent L e.1)≤D):
    chord (centeredReplica (n:=N.val) L V e)≤δ:=by
  unfold centeredReplica
  split
  · apply hV
    have hh:toNativeSite (physicalParent (m:=M.val) L e.1)=nativeCenteredParent L e.1:=by
      funext i
      exact fromNativeSiteCoord _ i
    simpa [hh] using he
  · have h1:chord (1:SU2)=0:=by
      rw [chord,traceReal_eq,XuGap.ActualU1AdjointAlgebraU01.fund_one]
      norm_num
    rw [h1]
    exact hδ

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopyCommonFrame432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopyWeakFromCoarseBall432
