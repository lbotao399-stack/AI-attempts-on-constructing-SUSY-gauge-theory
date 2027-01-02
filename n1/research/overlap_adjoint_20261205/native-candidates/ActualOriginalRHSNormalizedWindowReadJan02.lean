import B7ActualOldRHSXiLocalAuxQueries432
import B7ActualOldRHSXiDecodedInstruction432

/-! Original actual complete per-site ξ query keys imply equality
of the literal normalized color/mark record, including its center
mark and actual inverse signed permutation. Native replay pending. -/
namespace Step17Source.Occupied.OriginalRHSNormalizedWindowReadJan02
open Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
variable {n:ℕ}[NeZero n](r:ℕ)
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
local instance : DecidableEq (RecordDisplacement (384*r)):=Classical.decEq _
variable (a a':DisplacementFields (n:=n) (384*r))
variable (m m':ScaledMarks n PhysicalSignedTagGroup)
variable (centers:Finset (Site n))
local notation "ColorQ"=>Σc:ActualOldRHSPhysicalCycle432 n r,Fin (actualOldRHSPhysicalCycleLen432 n r c)
variable (hColor:∀k:ColorQ,k∈actualOldRHSColorCompleteQueries432 r centers→
 actualOldRHSColorQueryValue432 r a k=actualOldRHSColorQueryValue432 r a' k)
variable (hMark:∀k,k∈actualOldRHSMarkCompleteQueries432 r centers→m k=m' k)

def spatialBall {b:ℕ}(g:PhysicalSignedTagGroup)(z:RecordBall b):RecordBall b :=
  signedBallEquiv (actualOldRHSOrientedToAxisPerm432 g.1⁻¹)
    (actualOldRHSOrientedToSigns432 g.1⁻¹) b z

def spatialDisp {b:ℕ}(g:PhysicalSignedTagGroup)(v:RecordDisplacement b):RecordDisplacement b :=
  signedDisplacementRead (actualOldRHSOrientedToAxisPerm432 g.1⁻¹)
    (actualOldRHSOrientedToSigns432 g.1⁻¹) b v

theorem nativeLiftAdd (x:Site n)(z:Index):
    nativeDisplacement (n:=n) (actualOldRHSPhysicalLift432 x+z)=x+nativeDisplacement z := by
  funext i
  simp [nativeDisplacement,actualOldRHSPhysicalLift432,Int.cast_add,Pi.add_apply]

theorem actualCenterMark_eq (x:Site n)(hx:x∈centers):
    actualOldRHSCenterMark432 m (actualOldRHSPhysicalLift432 x)=
      actualOldRHSCenterMark432 m' (actualOldRHSPhysicalLift432 x) := by
  let z:RecordBall (384^2*r):=⟨0,by intro i;simp⟩
  have h:=hMark (actualOldRHSMarkQueryKey432 r x z)
    (actualOldRHSMarkCompleteRead432 r centers x hx z)
  simpa [actualOldRHSCenterMark432,actualAuxLift,actualOldRHSMarkQueryKey432,z] using h

/-- The actual normalized record reads are a permutation of the
complete raw material queries, including all original displacement
directions. No replacing site color by an independent random variable. -/
theorem actualNormalizedColor_eq (x:Site n)(hx:x∈centers):
    actualOldRHSNormalizedColor432 r a m (actualOldRHSPhysicalLift432 x)=
      actualOldRHSNormalizedColor432 r a' m' (actualOldRHSPhysicalLift432 x) := by
  have hm:=actualCenterMark_eq r m m' centers hMark x hx
  let g:=actualOldRHSCenterMark432 m (actualOldRHSPhysicalLift432 x)
  funext v z
  let v':RecordDisplacement (384*r):=spatialDisp g v
  let z':RecordBall (384*r):=spatialBall g z
  have hc:=hColor (actualOldRHSColorQueryKey432 r x v' z')
    (actualOldRHSColorCompleteRead432 r centers x hx v' z')
  rw [actualOldRHSColorQueryRead,actualOldRHSColorQueryRead] at hc
  unfold actualOldRHSNormalizedColor432
  rw [←hm]
  change actualColorLift (384*r) a v'.val.val (actualOldRHSPhysicalLift432 x+z'.val)=
    actualColorLift (384*r) a' v'.val.val (actualOldRHSPhysicalLift432 x+z'.val)
  unfold actualColorLift
  rw [dif_pos ⟨v'.val.property,v'.property⟩,dif_pos ⟨v'.val.property,v'.property⟩,
    nativeLiftAdd]
  exact hc

theorem actualNormalizedMark_eq (x:Site n)(hx:x∈centers):
    actualOldRHSNormalizedMark432 r m (actualOldRHSPhysicalLift432 x)=
      actualOldRHSNormalizedMark432 r m' (actualOldRHSPhysicalLift432 x) := by
  have hm:=actualCenterMark_eq r m m' centers hMark x hx
  let g:=actualOldRHSCenterMark432 m (actualOldRHSPhysicalLift432 x)
  funext z
  let z':RecordBall (384^2*r):=spatialBall g z
  have he:=hMark (actualOldRHSMarkQueryKey432 r x z')
    (actualOldRHSMarkCompleteRead432 r centers x hx z')
  unfold actualOldRHSNormalizedMark432
  rw [←hm]
  change g⁻¹ * m (actualOldRHSMarkQueryKey432 r x z')=
    g⁻¹ * m' (actualOldRHSMarkQueryKey432 r x z')
  rw [he]

theorem actualNormalizedRecord_eq (x:Site n)(hx:x∈centers):
    actualOldRHSNormalizedRecord432 r a m (actualOldRHSPhysicalLift432 x)=
      actualOldRHSNormalizedRecord432 r a' m' (actualOldRHSPhysicalLift432 x):=
  Prod.ext (actualNormalizedColor_eq r a a' m m' centers hColor hMark x hx)
    (actualNormalizedMark_eq r m m' centers hMark x hx)

/-- One volume-independent finite master color list from the exact
original normalized record numbering, not the observed global
site-color list. Every actual decoded site number belongs to it. -/
def actualMasterColorSet
    (numbering:ActualOldRHSFiniteColorRecord432 r×ActualOldRHSFiniteMarkRecord432 r→ℕ):
    Finset ℕ := (Finset.univ.image numbering)

theorem actualMasterColor_mem
    (numbering:ActualOldRHSFiniteColorRecord432 r×ActualOldRHSFiniteMarkRecord432 r→ℕ)
    (x:Site n):
    numbering (actualOldRHSNormalizedRecord432 r a m (actualOldRHSPhysicalLift432 x))∈
      actualMasterColorSet r numbering :=
  Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem actualNumberedColor_eq
    (numbering:ActualOldRHSFiniteColorRecord432 r×ActualOldRHSFiniteMarkRecord432 r→ℕ)
    (x:Site n)(hx:x∈centers):
    numbering (actualOldRHSNormalizedRecord432 r a m (actualOldRHSPhysicalLift432 x))=
      numbering (actualOldRHSNormalizedRecord432 r a' m' (actualOldRHSPhysicalLift432 x)):=
  congrArg numbering (actualNormalizedRecord_eq r a a' m m' centers hColor hMark x hx)


end
end Step17Source.Occupied.OriginalRHSNormalizedWindowReadJan02
