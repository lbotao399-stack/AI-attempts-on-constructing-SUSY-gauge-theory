import B7ActualOldOrdinaryNativeWindows432
import ActualOldNativeSignedStoredPullComposition432
import ActualOldPhysicalActiveCoordinatePatchTransport432

/-! Exact original §10.4.2 midpoint-window geometry for the
actual old single N grid. Doubled midpoint 2x+e_axis is
transformed as a signed coordinate, since a reversed stored
edge changes lower base to −x−1. Includes every color, no
shortest-path or half-grid replacement. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeOwnerFineCount851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
local notation "H"=>ActualFirstSignedChannel432

theorem actualOldNativeSignedStoredCoordAll432(cut:Paper.Lattice N)(h:H)
    (e:Link N.val)(i:Fin 4):
    toNativeSite (actualOldOrdinarySignedNativeStored432 cut h e).1 (h.1 i)=
      if h.2 i then toNativeSite e.1 i else
        -toNativeSite e.1 i-(if i=e.2 then 1 else 0):=by
  rw [actualOldNativeSignedStoredStartRetreat432]
  by_cases he:h.2 e.2
  · rw [if_pos he,actualOldSignedOrientedCoord432 cut h e.1 i]
    by_cases hi:h.2 i
    · simp [hi]
    · have hne:i≠e.2:=by intro hh;subst i;exact hi he
      simp [hi,hne]
  · rw [if_neg he]
    have h:=actualOldSignedOrientedCoord432 cut h e.1 i
    by_cases hi:h.2 i <;> by_cases hh:i=e.2 <;>
      simp_all [toNativeSite,retreat_coord] <;> abel

/-- Lifted coordinate modulo N may be any integer. Twice that
lift modulo 2N is independent of its representative. -/
theorem actualOldMidpointLiftCoord432(e:Link N.val)(i:Fin 4)(v:ℤ)
    (hv:toNativeSite e.1 i=(v:ZMod N.val)):
    actualOldOrdinaryMidpoint432 N e i=
      ((2*v+(if i=e.2 then 1 else 0):ℤ):ZMod (2*N.val)):=by
  let x:ℤ:=(coord e.1 i).val
  obtain ⟨k,hk⟩:(N.val:ℤ)∣v-x:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa [toNativeSite,x] using hv.symm)
  unfold actualOldOrdinaryMidpoint432
  have hdiff:2*v+(if i=e.2 then 1 else 0)=
      (2*x+(if i=e.2 then 1 else 0))+(2*N.val:ℤ)*k:=by
    push_cast;linarith
  rw [hdiff]
  push_cast
  simp [x]

theorem actualOldSignedPhysicalMidpointCoord432(cut:Paper.Lattice N)(h:H)(e:Link N.val)
    (i:Fin 4):
    actualOldOrdinaryMidpoint432 N (actualOldOrdinarySignedNativeStored432 cut h e) (h.1 i)=
      if h.2 i then actualOldOrdinaryMidpoint432 N e i else -actualOldOrdinaryMidpoint432 N e i:=by
  let v:ℤ:=(coord e.1 i).val
  have hv:toNativeSite e.1 i=(v:ZMod N.val):=by simp [toNativeSite,v]
  have hx:=actualOldNativeSignedStoredCoordAll432 cut h e i
  rw [hv] at hx
  rw [actualOldMidpointLiftCoord432 e i v hv]
  by_cases hi:h.2 i
  · rw [if_pos hi] at hx ⊢
    rw [actualOldMidpointLiftCoord432 _ _ v hx,actualOldSignedNativeStoredAxis432]
    simp
  · rw [if_neg hi] at hx ⊢
    let q:ℤ:=-v-(if i=e.2 then 1 else 0)
    have hq:toNativeSite (actualOldOrdinarySignedNativeStored432 cut h e).1 (h.1 i)=
      (q:ZMod N.val):=by simpa [q] using hx
    rw [actualOldMidpointLiftCoord432 _ _ q hq,actualOldSignedNativeStoredAxis432]
    by_cases he:i=e.2 <;> simp [q,he] <;> ring

theorem actualOldSignedPhysicalMidpointMap432(cut:Paper.Lattice N)(h:H)(e:Link N.val):
    actualOldOrdinaryMidpoint432 N (actualOldOrdinarySignedNativeStored432 cut h e)=
      actualOldNativeSignedCoord432 h (actualOldOrdinaryMidpoint432 N e):=by
  funext j
  obtain ⟨i,rfl⟩:=h.1.surjective j
  simpa [actualOldNativeSignedCoord432] using actualOldSignedPhysicalMidpointCoord432 cut h e i

theorem actualOldSignedNativeDistEq432{m:ℕ}[NeZero m](h:H)(x y:NativeSite m):
    nativeSupDist (actualOldNativeSignedCoord432 h x) (actualOldNativeSignedCoord432 h y)=
      nativeSupDist x y:=by
  apply le_antisymm (actualOldNativeSignedDistUpper432 h x y)
  have hI(u:NativeSite m):actualOldNativeSignedCoord432 (actualOldSignedChannelInverse432 h)
      (actualOldNativeSignedCoord432 h u)=u:=by
    funext j
    by_cases hj:h.2 j <;>
      simp [actualOldNativeSignedCoord432,actualOldSignedChannelInverse432,hj]
  have he:=actualOldNativeSignedDistUpper432 (actualOldSignedChannelInverse432 h)
    (actualOldNativeSignedCoord432 h x) (actualOldNativeSignedCoord432 h y)
  simpa [hI] using he

theorem actualOldSignedPhysicalMidpointDist432(cut:Paper.Lattice N)(h:H)(a b:Link N.val):
    nativeSupDist (actualOldOrdinaryMidpoint432 N (actualOldOrdinarySignedNativeStored432 cut h a))
      (actualOldOrdinaryMidpoint432 N (actualOldOrdinarySignedNativeStored432 cut h b))=
      nativeSupDist (actualOldOrdinaryMidpoint432 N a) (actualOldOrdinaryMidpoint432 N b):=by
  rw [actualOldSignedPhysicalMidpointMap432,actualOldSignedPhysicalMidpointMap432,
    actualOldSignedNativeDistEq432]

theorem actualOldSignedMidpointPatchMem432(cut:Paper.Lattice N)(h:H)
    (radius:ℕ)(a:Link N.val)(q:ActualOldOrdinaryNativeCol432 N)(c:Fin 3):
    q∈actualOldOrdinaryMidpointWindow432 N radius a↔
      (actualOldOrdinarySignedNativeStored432 cut h q.1,c)∈
        actualOldOrdinaryMidpointWindow432 N radius (actualOldOrdinarySignedNativeStored432 cut h a):=by
  simp [actualOldOrdinaryMidpointWindow432,actualOldSignedPhysicalMidpointDist432]

end
end Step17Source.Occupied.Marked