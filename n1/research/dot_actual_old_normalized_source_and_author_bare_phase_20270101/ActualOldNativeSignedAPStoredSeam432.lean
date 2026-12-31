import ActualOldNativeSignedAPPhase432

/-! Exact physical native stored-link AP seam identity under
the actual older same-grid signed channel, using the original
siteEquiv shift cut+1. Coordinate phase is tied to actual
physical native site, not the chart's untransformed anchor.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldNativeAPCoord432(x:Site N.val):Fin 4→ZMod N.val:=
  fun i=>ZMod.finEquiv N.val (coord x i)

theorem actualOldNativeAPCoordPaper432(cut:Paper.Lattice N)(x:Site N.val)(i:Fin 4):
    actualOldNativeAPCoord432 x i=(siteEquiv N cut x) i-cut i-1:=by
  unfold actualOldNativeAPCoord432
  rw [site_apply]
  abel

theorem actualOldNativeAPCoordAdvance432(x:Site N.val)(i:Fin 4):
    actualOldNativeAPCoord432 (advance x i)=
      actualOldAPCoordinateAdvance432 (actualOldNativeAPCoord432 x) i:=by
  funext j
  unfold actualOldNativeAPCoord432 actualOldAPCoordinateAdvance432
  rw [advance_coord,map_add]
  by_cases h:j=i <;> simp [h]

theorem actualOldNativeAPCoordSeam432(cut:Paper.Lattice N)(x:Site N.val)(i:Fin 4):
    spinSeam x i=actualOldAPCoordinateSign432 (actualOldNativeAPCoord432 x i):=by
  rw [seam_equal N cut]
  unfold actualOldAPCoordinateSign432
  rw [actualOldNativeAPCoordPaper432 cut x i]
  have he:((siteEquiv N cut x) i-cut i-1=-1)↔(siteEquiv N cut x) i=cut i:=by
    constructor <;> intro h
    · have hh:=congrArg (fun a:ZMod N.val=>a+cut i+1) h
      simpa only [sub_add_cancel,neg_add_cancel,zero_add,add_assoc] using hh
    · rw [h]
      abel
  simp [he]

theorem actualOldSignedNativeStoredAxis432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(e:Link N.val):
    (actualOldOrdinarySignedNativeStored432 cut h e).2=h.1 e.2:=by
  rcases e with ⟨x,i⟩
  by_cases hs:h.2 i <;>
    simp [actualOldOrdinarySignedNativeStored432,actualFirstSignedMidStoredAt432,hs]

/-- The actual physical transformed positive stored base on
its own mapped axis: x or −x−1 after removing the actual
physical pivot cut+1. -/
theorem actualOldSignedNativeStoredAPCoord432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(e:Link N.val):
    actualOldNativeAPCoord432 (actualOldOrdinarySignedNativeStored432 cut h e).1 (h.1 e.2)=
      if h.2 e.2 then actualOldNativeAPCoord432 e.1 e.2
      else -actualOldNativeAPCoord432 e.1 e.2-1:=by
  rcases e with ⟨x,i⟩
  rw [actualOldNativeAPCoordPaper432 cut,actualOldNativeAPCoordPaper432 cut]
  by_cases hs:h.2 i
  · simp [actualOldOrdinarySignedNativeStored432,actualFirstSignedMidStoredAt432,
      actualFirstSignedMidSiteAt432,actualFirstSignedSite432,hs,Pi.add_apply,Pi.sub_apply]
    abel
  · simp [actualOldOrdinarySignedNativeStored432,actualFirstSignedMidStoredAt432,
      actualFirstSignedMidSiteAt432,actualFirstSignedSite432,hs,Pi.add_apply,Pi.sub_apply,
      Paper.unitStep]
    abel

def actualOldNativeSignedAPPhase432(h:ActualFirstSignedChannel432)(x:Site N.val):ℂ:=
  actualOldSignedAPLocalPhase432 h.2 (actualOldNativeAPCoord432 x)

/-- TRUE original AP seam phase relation on each actual
positive stored link, using its exact signed stored image.
The physical gauge link value is not multiplied by χ. -/
theorem actualOldNativeSignedStoredSeam432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(e:Link N.val):
    spinSeam (actualOldOrdinarySignedNativeStored432 cut h e).1
      (actualOldOrdinarySignedNativeStored432 cut h e).2=
      actualOldNativeSignedAPPhase432 h e.1*
      actualOldNativeSignedAPPhase432 h (advance e.1 e.2)*spinSeam e.1 e.2:=by
  rw [actualOldSignedNativeStoredAxis432,actualOldNativeAPCoordSeam432 cut,
    actualOldSignedNativeStoredAPCoord432 cut h e,actualOldNativeAPCoordSeam432 cut e.1 e.2]
  unfold actualOldNativeSignedAPPhase432
  rw [actualOldNativeAPCoordAdvance432]
  exact actualOldSignedAPCoordinateEdge432 h.2 (actualOldNativeAPCoord432 e.1) e.2

end
end Step17Source.Occupied.Marked
