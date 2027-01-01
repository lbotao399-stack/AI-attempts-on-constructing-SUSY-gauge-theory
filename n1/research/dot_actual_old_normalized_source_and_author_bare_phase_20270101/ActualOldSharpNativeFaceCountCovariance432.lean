import ActualOldSharpSignedRegisteredFaceCovariance432
import ActualOldSharpFinalKPhysicalMarkMultiplicity432

/-! Exact bridge between the original native sharp failed-face
roster (positive sorted axes only) and the actual registered
physical face type of the signed row source. No new face count. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def actualOldSharpRegisteredFaceKey432(f:RegisteredFace N.val):OldPlaquetteIndex N.val:=
  (f.1,orderedFaceAxis f.2 0,orderedFaceAxis f.2 1)

theorem actualOldSharpRegisteredAxesIncreasing432(I:HistTwo):
    orderedFaceAxis I 0<orderedFaceAxis I 1:=by
  revert I
  decide

theorem actualOldSharpRegisteredFaceKeyInjective432:
    Function.Injective (actualOldSharpRegisteredFaceKey432 (N:=N)):=by
  intro p q h
  have hx:p.1=q.1:=congrArg Prod.fst h
  have hi:orderedFaceAxis p.2 0=orderedFaceAxis q.2 0:=
    congrArg (fun d:OldPlaquetteIndex N.val=>d.2.1) h
  have hj:orderedFaceAxis p.2 1=orderedFaceAxis q.2 1:=
    congrArg (fun d:OldPlaquetteIndex N.val=>d.2.2) h
  have hI:p.2=q.2:=by
    apply Subtype.ext
    rw [(actualOldRegisteredFaceAxes432 p.2).1,(actualOldRegisteredFaceAxes432 q.2).1,hi,hj]
  exact Prod.ext hx hI

theorem actualOldSharpRegisteredAxesSurj432(i j:Fin 4)(h:i<j):
    ∃I:HistTwo,orderedFaceAxis I 0=i∧orderedFaceAxis I 1=j:=by
  revert i j
  decide

def actualOldSharpRegisteredFaceEmbed432:
    RegisteredFace N.val↪OldPlaquetteIndex N.val:=
  ⟨actualOldSharpRegisteredFaceKey432,actualOldSharpRegisteredFaceKeyInjective432⟩

/-- Exactly the actual original native positive failed-face
roster, including all actual physical sites and orientations. -/
theorem actualOldSharpRegisteredFailedExact432(η:ℝ)(U:Config N.val):
    (actualOldSharpRegisteredFailed432 η U).map actualOldSharpRegisteredFaceEmbed432=
      actualOldStartupFailed432 η U:=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨f,hf,rfl⟩:=Finset.mem_map.mp hp
    have hbad:η<actualOldSharpRegisteredChord432 U f:=(Finset.mem_filter.mp hf).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,actualOldSharpRegisteredAxesIncreasing432 f.2,hbad⟩
  · intro hp
    obtain ⟨_,hi,hbad⟩:=Finset.mem_filter.mp hp
    obtain ⟨I,h0,h1⟩:=actualOldSharpRegisteredAxesSurj432 p.2.1 p.2.2 hi
    let f:RegisteredFace N.val:=(p.1,I)
    have he:actualOldSharpRegisteredFaceKey432 f=p:=by
      rcases p with ⟨x,i,j⟩
      simp [f,actualOldSharpRegisteredFaceKey432,h0,h1]
    exact Finset.mem_map.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa [actualOldSharpRegisteredChord432,f,h0,h1] using hbad⟩,he⟩

theorem actualOldSharpRegisteredCountExact432(η:ℝ)(U:Config N.val):
    (actualOldSharpRegisteredFailed432 η U).card=
      (actualOldStartupFailed432 η U).card:=by
  have h:=congrArg Finset.card (actualOldSharpRegisteredFailedExact432 η U)
  simpa using h

theorem actualOldSharpNativeFailedCountSigned432(cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (η:ℝ)(U:Config N.val):
    (actualOldStartupFailed432 η (actualOldOrdinarySignedNativeField432 N cut U h)).card=
      (actualOldStartupFailed432 η U).card:=by
  rw [←actualOldSharpRegisteredCountExact432,←actualOldSharpRegisteredCountExact432]
  exact actualOldSharpRegisteredSignedCount432 cut h η U

/-- The exact external complex physical sharp multiplier has
the same literal native count in every actual signed channel.
At real endpoints it is real, at complex w conjugate
parameter transforms separately; no new physical scalar law. -/
theorem actualOldSharpNativeComplexSigned432(cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (η:ℝ)(z:ℂ)(U:Config N.val):
    z^(actualOldStartupFailed432 η (actualOldOrdinarySignedNativeField432 N cut U h)).card=
      z^(actualOldStartupFailed432 η U).card:=by
  rw [actualOldSharpNativeFailedCountSigned432]

end
end Step17Source.Occupied.Marked
