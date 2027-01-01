import ActualOldSignedPhysicalFaceChord432

/-! Literal physical stored positive face bijection in each signed
ordinary channel. Lower-face coordinate used ONLY for chord/flag
identity; oriented-start owner anchors stay separate. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

def actualOldSignedPlaneImage432 (h:H)(I:HistTwo):HistTwo:=
  ⟨I.val.map h.1.toEmbedding,by simp [I.property]⟩

def actualOldSignedPlaneInv432 (h:H)(I:HistTwo):HistTwo:=
  ⟨I.val.map h.1.symm.toEmbedding,by simp [I.property]⟩

theorem actualOldSignedPlaneLeft432 (h:H)(I:HistTwo):
    actualOldSignedPlaneInv432 h (actualOldSignedPlaneImage432 h I)=I:=by
  apply Subtype.ext
  ext i
  simp [actualOldSignedPlaneInv432,actualOldSignedPlaneImage432]

theorem actualOldSignedPlaneRight432 (h:H)(I:HistTwo):
    actualOldSignedPlaneImage432 h (actualOldSignedPlaneInv432 h I)=I:=by
  apply Subtype.ext
  ext i
  simp [actualOldSignedPlaneInv432,actualOldSignedPlaneImage432]

theorem actualOldRegisteredFaceAxes432 (I:HistTwo):
    I.val={orderedFaceAxis I 0,orderedFaceAxis I 1} ∧ orderedFaceAxis I 0≠orderedFaceAxis I 1:=by
  revert I
  decide

theorem actualOldSignedPlaneOrder432 (h:H)(I:HistTwo):
    (orderedFaceAxis (actualOldSignedPlaneImage432 h I) 0=h.1 (orderedFaceAxis I 0) ∧
      orderedFaceAxis (actualOldSignedPlaneImage432 h I) 1=h.1 (orderedFaceAxis I 1)) ∨
    (orderedFaceAxis (actualOldSignedPlaneImage432 h I) 0=h.1 (orderedFaceAxis I 1) ∧
      orderedFaceAxis (actualOldSignedPlaneImage432 h I) 1=h.1 (orderedFaceAxis I 0)):=by
  revert h I
  decide

def actualOldSignedPhysicalFaceShift432 (h:H)(I:HistTwo):Paper.Lattice N:=
  (if h.2 (orderedFaceAxis I 0) then 0 else Paper.unitStep (h.1 (orderedFaceAxis I 0)))+
  (if h.2 (orderedFaceAxis I 1) then 0 else Paper.unitStep (h.1 (orderedFaceAxis I 1)))

def actualOldSignedNativeFace432 (cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val):RegisteredFace N.val:=
  ((siteEquiv N cut).symm (actualFirstSignedMidSiteAt432 N h (cut+1) (siteEquiv N cut f.1)-
    actualOldSignedPhysicalFaceShift432 h f.2),actualOldSignedPlaneImage432 h f.2)

def actualOldSignedNativeFaceInv432 (cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val):RegisteredFace N.val:=
  let I:=actualOldSignedPlaneInv432 h f.2
  ((siteEquiv N cut).symm ((cut+1)+actualFirstSignedSiteInv432 h
    (siteEquiv N cut f.1+actualOldSignedPhysicalFaceShift432 h I-(cut+1))),I)

theorem actualOldSignedNativeFaceInvLeft432 (cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val):
    actualOldSignedNativeFaceInv432 cut h (actualOldSignedNativeFace432 cut h f)=f:=by
  rcases f with ⟨x,I⟩
  simp [actualOldSignedNativeFaceInv432,actualOldSignedNativeFace432,actualOldSignedPlaneLeft432,
    actualFirstSignedMidSiteAt432,actualFirstSignedSiteInv_left432]

theorem actualOldSignedNativeFaceInvRight432 (cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val):
    actualOldSignedNativeFace432 cut h (actualOldSignedNativeFaceInv432 cut h f)=f:=by
  rcases f with ⟨x,I⟩
  simp [actualOldSignedNativeFaceInv432,actualOldSignedNativeFace432,actualOldSignedPlaneRight432,
    actualFirstSignedMidSiteAt432,actualFirstSignedSiteInv_right432] <;> abel

def actualOldSignedNativeFaceEquiv432 (cut:Paper.Lattice N)(h:H):
    Equiv.Perm (RegisteredFace N.val) where
  toFun:=actualOldSignedNativeFace432 cut h
  invFun:=actualOldSignedNativeFaceInv432 cut h
  left_inv:=actualOldSignedNativeFaceInvLeft432 cut h
  right_inv:=actualOldSignedNativeFaceInvRight432 cut h

theorem actualOldSignedNativeFaceLowerRead432 (cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val):
    siteEquiv N cut (actualOldSignedNativeFace432 cut h f).1=
      actualOldSignedPhysicalFaceLower432 cut h (siteEquiv N cut f.1)
        (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1):=by
  simp [actualOldSignedNativeFace432,actualOldSignedPhysicalFaceShift432,
    actualOldSignedPhysicalFaceLower432] <;> abel

/-- Chord of the signed chart face is the same physical lower
positive face under the actual bijection, including sorted axis
swap via inversion. The owner's oriented start stays untouched. -/
theorem actualOldSignedPhysicalRegisteredFaceChord432 (cut:Paper.Lattice N)(h:H)
    (U:Paper.GaugeField N)(f:RegisteredFace N.val):
    let F:=actualOldSignedNativeFace432 cut h f
    chord (sourceLink (Paper.plaquette (actualFirstSignedMidPullFieldAt432 N h (cut+1) U)
      (siteEquiv N cut f.1) (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)))=
      chord (sourceLink (Paper.plaquette U (siteEquiv N cut F.1)
        (orderedFaceAxis F.2 0) (orderedFaceAxis F.2 1))) :=by
  dsimp only
  rw [actualOldSignedPhysicalFaceChord432,actualOldSignedNativeFaceLowerRead432]
  rcases actualOldSignedPlaneOrder432 h f.2 with ⟨h0,h1⟩|⟨h0,h1⟩
  · rw [show orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 0=h.1 (orderedFaceAxis f.2 0) from h0,
      show orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 1=h.1 (orderedFaceAxis f.2 1) from h1]
  · rw [show orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 0=h.1 (orderedFaceAxis f.2 1) from h0,
      show orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 1=h.1 (orderedFaceAxis f.2 0) from h1,
      actualOldPaperPlaquetteSwap432,actualOldPaperChordInverse432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSignedPhysicalRegisteredFaceChord432
