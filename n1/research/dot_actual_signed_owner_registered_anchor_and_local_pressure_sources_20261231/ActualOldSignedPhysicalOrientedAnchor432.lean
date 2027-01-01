import B7ActualOldOrdinarySharedReferenceTable432
import ActualFirstTopBasedChord432

/-! Actual ordinary old channel row anchor is the physical IMAGE
of the oriented initial site, not the lower canonical positive face
base or the untransformed chart index. Positive stored face
base (for flags/chord identity) is separately defined by the
true negative-axis predecessor shifts. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

def actualOldSignedNativeOrientedStart432 (cut:Paper.Lattice N)(h:H)(x:Site N.val):Site N.val:=
  (siteEquiv N cut).symm (actualFirstSignedMidSiteAt432 N h (cut+1) (siteEquiv N cut x))

def actualOldSignedNativeOrientedStartInv432 (cut:Paper.Lattice N)(h:H)(x:Site N.val):Site N.val:=
  (siteEquiv N cut).symm ((cut+1)+actualFirstSignedSiteInv432 h (siteEquiv N cut x-(cut+1)))

theorem actualOldSignedNativeOrientedStartLeft432 (cut:Paper.Lattice N)(h:H)(x:Site N.val):
    actualOldSignedNativeOrientedStartInv432 cut h (actualOldSignedNativeOrientedStart432 cut h x)=x:=by
  simp [actualOldSignedNativeOrientedStartInv432,actualOldSignedNativeOrientedStart432,
    actualFirstSignedMidSiteAt432,actualFirstSignedSiteInv_left432]

theorem actualOldSignedNativeOrientedStartRight432 (cut:Paper.Lattice N)(h:H)(x:Site N.val):
    actualOldSignedNativeOrientedStart432 cut h (actualOldSignedNativeOrientedStartInv432 cut h x)=x:=by
  simp [actualOldSignedNativeOrientedStartInv432,actualOldSignedNativeOrientedStart432,
    actualFirstSignedMidSiteAt432,actualFirstSignedSiteInv_right432]

def actualOldSignedNativeOrientedStartEquiv432 (cut:Paper.Lattice N)(h:H):Equiv.Perm (Site N.val) where
  toFun:=actualOldSignedNativeOrientedStart432 cut h
  invFun:=actualOldSignedNativeOrientedStartInv432 cut h
  left_inv:=actualOldSignedNativeOrientedStartLeft432 cut h
  right_inv:=actualOldSignedNativeOrientedStartRight432 cut h

theorem actualOldSignedNativeStoredStart432 (cut:Paper.Lattice N)(h:H)(e:Link N.val):
    (actualOldOrdinarySignedNativeStored432 cut h e).1=
      if h.2 e.2 then actualOldSignedNativeOrientedStart432 cut h e.1 else
        (siteEquiv N cut).symm ((siteEquiv N cut (actualOldSignedNativeOrientedStart432 cut h e.1))-
          Paper.unitStep (h.1 e.2)):=by
  rcases e with ⟨x,i⟩
  by_cases hi:h.2 i <;>
    simp [actualOldOrdinarySignedNativeStored432,actualOldSignedNativeOrientedStart432,
      actualFirstSignedMidStoredAt432,hi]

/-- Lower positive face base in physical Paper storage. The axis
order is still the image of the original two axes; sorting may
invert the plaquette, not alter the chord. -/
def actualOldSignedPhysicalFaceLower432 (cut:Paper.Lattice N)(h:H)
    (x:Paper.Lattice N)(i j:Fin 4):Paper.Lattice N:=
  actualFirstSignedMidSiteAt432 N h (cut+1) x-
    (if h.2 i then 0 else Paper.unitStep (h.1 i))-
    (if h.2 j then 0 else Paper.unitStep (h.1 j))

def actualOldSignedNativeFaceLower432 (cut:Paper.Lattice N)(h:H)
    (x:Site N.val)(i j:Fin 4):Site N.val:=
  (siteEquiv N cut).symm (actualOldSignedPhysicalFaceLower432 cut h (siteEquiv N cut x) i j)

/-- The physical oriented start is one of the four vertices
of its own canonical positive face, regardless of signs. -/
theorem actualOldSignedPhysicalStartIncident432 (cut:Paper.Lattice N)(h:H)
    (x:Paper.Lattice N)(i j:Fin 4):
    let y:=actualOldSignedPhysicalFaceLower432 cut h x i j
    let q:=actualFirstSignedMidSiteAt432 N h (cut+1) x
    q=y ∨ q=y+Paper.unitStep (h.1 i) ∨
      q=y+Paper.unitStep (h.1 j) ∨
      q=y+Paper.unitStep (h.1 i)+Paper.unitStep (h.1 j):=by
  dsimp only
  by_cases hi:h.2 i <;> by_cases hj:h.2 j
  · left; simp [actualOldSignedPhysicalFaceLower432,hi,hj]
  · right; right; left
    simp [actualOldSignedPhysicalFaceLower432,hi,hj]
  · right; left
    simp [actualOldSignedPhysicalFaceLower432,hi,hj]
  · right; right; right
    simp [actualOldSignedPhysicalFaceLower432,hi,hj] <;> abel

/-- Signed chart row anchor in common output coordinates; do not
feed the untransformed native chart site to the physical owner. -/
def actualOldSignedCoarseAnchor432 (cut:Paper.Lattice N)(h:H)(x:Site N.val):NativeSite N.val:=
  toNativeSite (actualOldSignedNativeOrientedStart432 cut h x)

def actualOldSignedFineAnchor432 {M:ℕ+}
    (L:ℕ)(cut:Paper.Lattice N)(h:H)(x:Site N.val):NativeSite M.val:=
  nativeCenteredParent L (actualOldSignedNativeOrientedStart432 cut h x)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSignedPhysicalStartIncident432
