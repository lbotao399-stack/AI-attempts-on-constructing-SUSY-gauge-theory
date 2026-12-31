import ActualOldSharpNativeFaceCountCovariance432

/-! Literal per-face marker values transform with the actual
signed positive face map before any sum. Both external
unmarked scalar and one genuine marked test use the same
true physical failure event. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldSharpNativeFailedFaceSigned432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(η:ℝ)
    (U:Config N.val)(f:RegisteredFace N.val):
    actualOldSharpRegisteredFaceKey432 f∈
      actualOldStartupFailed432 η (actualOldOrdinarySignedNativeField432 N cut U h) ↔
    actualOldSharpRegisteredFaceKey432 (actualOldSignedNativeFace432 cut h f)∈
      actualOldStartupFailed432 η U:=by
  have hf:∀V:Config N.val,∀p:RegisteredFace N.val,
      actualOldSharpRegisteredFaceKey432 p∈actualOldStartupFailed432 η V ↔
        η<actualOldSharpRegisteredChord432 V p:=by
    intro V p
    simp [actualOldStartupFailed432,actualOldSharpRegisteredFaceKey432,
      actualOldSharpRegisteredChord432,actualOldSharpRegisteredAxesIncreasing432 p.2]
  rw [hf,hf,actualOldSharpRegisteredSignedChord432 cut h U f]

theorem actualOldSharpNativeUnmarkedFaceSigned432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(η z:ℝ)
    (U:Config N.val)(f:RegisteredFace N.val):
    actualOldSharpScalar432 η z (actualOldOrdinarySignedNativeField432 N cut U h)
      (actualOldSharpRegisteredFaceKey432 f)=
    actualOldSharpScalar432 η z U
      (actualOldSharpRegisteredFaceKey432 (actualOldSignedNativeFace432 cut h f)):=by
  simp [actualOldSharpScalar432,actualOldSharpNativeFailedFaceSigned432 cut h η U f]

/-- One actual whole same final K marker's failed count under
the genuine selected owner/face map. The hOwner is the actual
FULL SUPPORT transformed owner membership receipt, not just
the same numerical output field or a fake graph partition.
The exact face map above supplies the physical failure event. -/
theorem actualOldSharpSignedSelectedFaceCount432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(η:ℝ)
    (U:Config N.val)(A B:Finset (RegisteredFace N.val))
    (hOwner:A.map (actualOldSignedNativeFaceEquiv432 cut h).toEmbedding=B):
    (A.filter (fun f=>η<actualOldSharpRegisteredChord432
      (actualOldOrdinarySignedNativeField432 N cut U h) f)).card=
      (B.filter (fun f=>η<actualOldSharpRegisteredChord432 U f)).card:=by
  classical
  let e:=actualOldSignedNativeFaceEquiv432 cut h
  have he:(A.filter (fun f=>η<actualOldSharpRegisteredChord432
      (actualOldOrdinarySignedNativeField432 N cut U h) f)).map e.toEmbedding=
      B.filter (fun f=>η<actualOldSharpRegisteredChord432 U f):=by
    rw [←hOwner]
    ext f
    simp only [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨q,⟨hq,hbad⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,by simpa [e,actualOldSharpRegisteredSignedChord432 cut h U q] using hbad⟩
    · rintro ⟨⟨q,hq,rfl⟩,hbad⟩
      exact ⟨q,⟨hq,by simpa [e,actualOldSharpRegisteredSignedChord432 cut h U q] using hbad⟩,rfl⟩
  simpa using congrArg Finset.card he

end
end Step17Source.Occupied.Marked
