import ActualOldNativeCollarCentrality432
import ActualOldSignedNativeGroupFaceRead432
import ActualOldSharpSignedRegisteredMarker432

/-! Exact old original Wilson+smooth collar per-face weight
under actual native signed channels. Use genuine conjugated/
inverse physical positive face, not solely chord equality.
Actual gauge product reindex below is on registered positive
faces, no fermion or measure invariance inferred. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualMicroscopicRowsU01
open XuGap.ActualNativeCollarCompensatedStartup
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

def actualOldPaperFaceWeight432(β:ℝ)(V:Paper.GaugeField N)
    (x:Paper.Lattice N)(i j:Fin 4):ℝ:=
  plaquetteWeight β (fundamental (sourceLink (Paper.plaquette V x i j)))

theorem actualOldPaperFaceWeightSwap432(β:ℝ)(V:Paper.GaugeField N)
    (x:Paper.Lattice N)(i j:Fin 4):
    actualOldPaperFaceWeight432 β V x j i=actualOldPaperFaceWeight432 β V x i j:=by
  unfold actualOldPaperFaceWeight432
  rw [actualOldPaperPlaquetteSwap432]
  let e:=HeldHaar.ownerSourceMulEquiv
  change plaquetteWeight β (fundamental (e ((Paper.plaquette V x i j)⁻¹)))=
    plaquetteWeight β (fundamental (e (Paper.plaquette V x i j)))
  rw [e.map_inv,actualOldPlaquetteWeightGroupInverse432]

theorem actualOldPaperFaceWeightSigned432(cut:Paper.Lattice N)(h:H)
    (V:Paper.GaugeField N)(β:ℝ)(x:Paper.Lattice N)(i j:Fin 4):
    actualOldPaperFaceWeight432 β
      (actualFirstSignedMidPullFieldAt432 N h (cut+1) V) x i j=
    actualOldPaperFaceWeight432 β V (actualOldSignedPhysicalFaceLower432 cut h x i j)
      (h.1 i) (h.1 j):=by
  obtain ⟨w,hw⟩:=actualOldSignedPlaquetteConjugate432 cut x h V i j
  unfold actualOldPaperFaceWeight432
  rw [hw]
  let e:=HeldHaar.ownerSourceMulEquiv
  change plaquetteWeight β (fundamental (e (w*(if h.2 i=h.2 j then
    Paper.plaquette V (actualOldSignedPhysicalFaceLower432 cut h x i j) (h.1 i) (h.1 j)
    else (Paper.plaquette V (actualOldSignedPhysicalFaceLower432 cut h x i j) (h.1 i) (h.1 j))⁻¹)*w⁻¹)))=_
  rw [e.map_mul,e.map_mul,e.map_inv,actualOldPlaquetteWeightGroupConjugate432]
  split
  · rfl
  · rw [e.map_inv,actualOldPlaquetteWeightGroupInverse432]
    rfl

def actualOldRegisteredGaugeFaceWeight432(β:ℝ)(U:Config N.val)(f:RegisteredFace N.val):ℝ:=
  plaquetteWeight β (plaquette U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))

theorem actualOldRegisteredSourceGaugeFaceWeight432
    (β:ℝ)(cut:Paper.Lattice N)(V:Paper.GaugeField N)(f:RegisteredFace N.val):
    actualOldRegisteredGaugeFaceWeight432 β (sourceConfig N cut V) f=
      actualOldPaperFaceWeight432 β V (siteEquiv N cut f.1)
        (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1):=by
  unfold actualOldRegisteredGaugeFaceWeight432 actualOldPaperFaceWeight432
  rw [actualOldSharpSourceConfigFace432]
  rfl

/-- Actual literal registered smooth-collar gauge factor
under the same physical signed native channel. -/
theorem actualOldRegisteredGaugeFaceWeightSigned432
    (β:ℝ)(cut:Paper.Lattice N)(h:H)(U:Config N.val)(f:RegisteredFace N.val):
    actualOldRegisteredGaugeFaceWeight432 β (actualOldOrdinarySignedNativeField432 N cut U h) f=
      actualOldRegisteredGaugeFaceWeight432 β U (actualOldSignedNativeFace432 cut h f):=by
  unfold actualOldOrdinarySignedNativeField432
  rw [actualOldRegisteredSourceGaugeFaceWeight432,actualOldPaperFaceWeightSigned432,
    ←actualOldSignedNativeFaceLowerRead432]
  have hre:=actualOldRegisteredSourceGaugeFaceWeight432 β cut
    (actualNativeFieldToPaper N cut U) (actualOldSignedNativeFace432 cut h f)
  rw [actualNativeFieldToPaper_reindex] at hre
  rw [hre]
  rcases actualOldSignedPlaneOrder432 h f.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · simp [actualOldSignedNativeFace432,hi,hj]
  · rw [show orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 0=h.1 (orderedFaceAxis f.2 1) from hi,
      show orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 1=h.1 (orderedFaceAxis f.2 0) from hj,
      actualOldPaperFaceWeightSwap432]

/-- Actual complete positive physical face product is unchanged
under the true registered signed equivalence. Original nested
positive-face product reindex into this type is separate. -/
theorem actualOldRegisteredGaugeProductSigned432
    (β:ℝ)(cut:Paper.Lattice N)(h:H)(U:Config N.val):
    (∏f:RegisteredFace N.val,
      actualOldRegisteredGaugeFaceWeight432 β (actualOldOrdinarySignedNativeField432 N cut U h) f)=
    ∏f:RegisteredFace N.val,actualOldRegisteredGaugeFaceWeight432 β U f:=by
  simp_rw [actualOldRegisteredGaugeFaceWeightSigned432 β cut h U]
  exact (actualOldSignedNativeFaceEquiv432 cut h).prod_comp
    (actualOldRegisteredGaugeFaceWeight432 β U)

end
end Step17Source.Occupied.Marked
