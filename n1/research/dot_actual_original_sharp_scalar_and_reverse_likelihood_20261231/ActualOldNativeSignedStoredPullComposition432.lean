import ActualOldAllChannelSignedRowGramCovariance432
import ActualOldSignedNativeParentRadius432
import ActualOldSignedPhysicalOrientedAnchor432

/-! Exact old actual pull composition on stored native fields.
A reflected oriented edge uses the actual lower predecessor.
For two signed pulls the lower endpoint of a twice-reversed
edge returns to the oriented start, not a second retreat.
This is the literal channel reindex used for all-H rows. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeOwnerFineCount851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432

theorem actualOldNativeSignedCoordThen432(h σ:H)(x:NativeSite N.val):
    actualOldNativeSignedCoord432 (actualOldSignedChannelThen432 h σ) x=
      actualOldNativeSignedCoord432 σ (actualOldNativeSignedCoord432 h x):=by
  funext j
  obtain ⟨i,rfl⟩:= (h.1.trans σ.1).surjective j
  rcases hi:h.2 i <;> rcases hs:σ.2 (h.1 i) <;>
    simp [actualOldNativeSignedCoord432,actualOldSignedChannelThen432,hi,hs]

theorem actualOldNativeSignedOrientedThen432(cut:Paper.Lattice N)(h σ:H)(x:Site N.val):
    actualOldSignedNativeOrientedStart432 cut (actualOldSignedChannelThen432 h σ) x=
      actualOldSignedNativeOrientedStart432 cut σ (actualOldSignedNativeOrientedStart432 cut h x):=by
  apply actualOldNativeSiteInjective432
  simp_rw [actualOldNativeSignedCoordRead432]
  exact actualOldNativeSignedCoordThen432 h σ (toNativeSite x)

theorem actualOldNativeSignedOrientedAdvance432(cut:Paper.Lattice N)(h:H)
    (x:Site N.val)(i:Fin 4):
    actualOldSignedNativeOrientedStart432 cut h (advance x i)=
      if h.2 i then advance (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i)
      else retreat (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i):=by
  apply actualOldNativeSiteInjective432
  funext j
  obtain ⟨k,rfl⟩:=h.1.surjective j
  have hh:=actualOldSignedOrientedCoord432 cut h x k
  have hh':=actualOldSignedOrientedCoord432 cut h (advance x i) k
  by_cases hi:h.2 i <;> by_cases hk:k=i <;> by_cases hs:h.2 k <;>
    simp_all [toNativeSite,advance_coord,retreat_coord] <;> abel

theorem actualOldNativeSignedOrientedRetreat432(cut:Paper.Lattice N)(h:H)
    (x:Site N.val)(i:Fin 4):
    actualOldSignedNativeOrientedStart432 cut h (retreat x i)=
      if h.2 i then retreat (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i)
      else advance (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i):=by
  have he:=actualOldNativeSignedOrientedAdvance432 cut h (retreat x i) i
  rw [advance_retreat] at he
  by_cases hi:h.2 i
  · simp only [hi,if_true] at he ⊢
    rw [he,retreat_advance]
  · simp only [hi,if_false] at he ⊢
    rw [he,advance_retreat]

theorem actualOldNativeSignedStoredStartRetreat432(cut:Paper.Lattice N)(h:H)
    (e:Link N.val):
    (actualOldOrdinarySignedNativeStored432 cut h e).1=
      if h.2 e.2 then actualOldSignedNativeOrientedStart432 cut h e.1 else
        retreat (actualOldSignedNativeOrientedStart432 cut h e.1) (h.1 e.2):=by
  rw [actualOldSignedNativeStoredStart432]
  by_cases he:h.2 e.2
  · simp [he]
  · simp only [he,if_false]
    apply (siteEquiv N cut).injective
    rw [Equiv.apply_symm_apply]
    have hh:=advance_equal N cut (retreat (actualOldSignedNativeOrientedStart432 cut h e.1) (h.1 e.2)) (h.1 e.2)
    rw [advance_retreat] at hh
    rw [hh]
    abel

theorem actualOldNativeSignedStoredThen432(cut:Paper.Lattice N)(h σ:H)(e:Link N.val):
    actualOldOrdinarySignedNativeStored432 cut σ (actualOldOrdinarySignedNativeStored432 cut h e)=
      actualOldOrdinarySignedNativeStored432 cut (actualOldSignedChannelThen432 h σ) e:=by
  apply Prod.ext
  · rw [actualOldNativeSignedStoredStartRetreat432,actualOldSignedNativeStoredAxis432,
      actualOldNativeSignedStoredStartRetreat432,actualOldNativeSignedStoredStartRetreat432,
      actualOldNativeSignedOrientedThen432]
    rcases hi:h.2 e.2 <;> rcases hs:σ.2 (h.1 e.2) <;>
      simp [actualOldSignedChannelThen432,hi,hs,actualOldNativeSignedOrientedRetreat432,
        retreat_advance,advance_retreat]
  · simp [actualOldSignedNativeStoredAxis432,actualOldSignedChannelThen432]

theorem actualOldNativeSignedFieldThen432(cut:Paper.Lattice N)(h σ:H)(U:Config N.val):
    actualOldOrdinarySignedNativeField432 N cut
      (actualOldOrdinarySignedNativeField432 N cut U σ) h=
      actualOldOrdinarySignedNativeField432 N cut U (actualOldSignedChannelThen432 h σ):=by
  funext e
  rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,
    actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredThen432,
    actualOldSignedNativeStoredAxis432]
  rcases hi:h.2 e.2 <;> rcases hs:σ.2 (h.1 e.2) <;>
    simp [actualOldSignedChannelThen432,hi,hs]

end
end Step17Source.Occupied.Marked