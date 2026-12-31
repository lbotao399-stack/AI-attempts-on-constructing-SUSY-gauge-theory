import ActualOldSignedPhysicalFaceEquiv432
import ActualOldAllChannelCopiedAffineRows432
import ActualOldSharpFinalKComplexCompleteRead432

/-! The actual old physical sharp marker's positive face
count is invariant under the SAME original signed channel.
Use author literal registered positive face equivalence,
exact native↔Paper same-cut plaquette and stored predecessor.
Source-only; no vacuum/fermion symmetry inference here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualMicroscopicRowsU01 XuGap.ActualNativeCollarCompensatedStartup
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

theorem actualOldPaperInverseValSharp432(u:Paper.SU2):
    (u⁻¹).val=star u.val:=by
  have hU:u.val*star u.val=(1:Matrix (Fin 2) (Fin 2) ℂ):=
    Unitary.mul_star_self_of_mem (Paper.unitary_su u)
  have hInv:(u⁻¹).val*u.val=(1:Matrix (Fin 2) (Fin 2) ℂ):=
    congrArg Subtype.val (inv_mul_cancel u)
  calc
    _=(u⁻¹).val*(u.val*star u.val):=by rw [hU,Matrix.mul_one]
    _=((u⁻¹).val*u.val)*star u.val:=by rw [Matrix.mul_assoc]
    _=_:=by rw [hInv,Matrix.one_mul]

/-- Exact same-cut native positive face equals literal Paper
group plaquette matrix. No independent field choice. -/
theorem actualOldSharpSourceConfigFace432(cut:Paper.Lattice N)(V:Paper.GaugeField N)
    (x:Site N.val)(i j:Fin 4):
    plaquette (sourceConfig N cut V) x i j=
      (Paper.plaquette V (siteEquiv N cut x) i j).val:=by
  simp [plaquette,Paper.plaquette,sourceConfig,fundamental,sourceLink_mat,
    advance_equal,actualOldPaperInverseValSharp432,mul_assoc]

def actualOldSharpRegisteredChord432(U:Config N.val)(f:RegisteredFace N.val):ℝ:=
  Real.sqrt (actualChordSquared
    (plaquette U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)))

theorem actualOldSharpRegisteredSourceChord432(cut:Paper.Lattice N)
    (V:Paper.GaugeField N)(f:RegisteredFace N.val):
    actualOldSharpRegisteredChord432 (sourceConfig N cut V) f=
      chord (sourceLink (Paper.plaquette V (siteEquiv N cut f.1)
        (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))):=by
  unfold actualOldSharpRegisteredChord432 actualChordSquared chord
  rw [actualOldSharpSourceConfigFace432]
  rfl

theorem actualOldSharpRegisteredSignedChord432(cut:Paper.Lattice N)(h:H)
    (U:Config N.val)(f:RegisteredFace N.val):
    actualOldSharpRegisteredChord432 (actualOldOrdinarySignedNativeField432 N cut U h) f=
      actualOldSharpRegisteredChord432 U (actualOldSignedNativeFace432 cut h f):=by
  unfold actualOldOrdinarySignedNativeField432
  rw [actualOldSharpRegisteredSourceChord432,
    actualOldSignedPhysicalRegisteredFaceChord432]
  rw [←actualOldSharpRegisteredSourceChord432,actualNativeFieldToPaper_reindex]

def actualOldSharpRegisteredFailed432(η:ℝ)(U:Config N.val):
    Finset (RegisteredFace N.val):=
  Finset.univ.filter fun f=>η<actualOldSharpRegisteredChord432 U f

theorem actualOldSharpRegisteredSignedFailed432(cut:Paper.Lattice N)(h:H)
    (η:ℝ)(U:Config N.val):
    (actualOldSharpRegisteredFailed432 η
      (actualOldOrdinarySignedNativeField432 N cut U h)).map
        (actualOldSignedNativeFaceEquiv432 cut h).toEmbedding=
      actualOldSharpRegisteredFailed432 η U:=by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨q,hq,hf⟩:=Finset.mem_map.mp hf
    subst f
    have hbad:η<actualOldSharpRegisteredChord432
        (actualOldOrdinarySignedNativeField432 N cut U h) q:=
      (Finset.mem_filter.mp hq).2
    rw [actualOldSharpRegisteredSignedChord432 cut h U q] at hbad
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩
  · intro hf
    let q:RegisteredFace N.val:=(actualOldSignedNativeFaceEquiv432 cut h).symm f
    have he:actualOldSignedNativeFace432 cut h q=f:=
      (actualOldSignedNativeFaceEquiv432 cut h).apply_symm_apply f
    refine Finset.mem_map.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    rw [actualOldSharpRegisteredSignedChord432 cut h U q,he]
    exact (Finset.mem_filter.mp hf).2

theorem actualOldSharpRegisteredSignedCount432(cut:Paper.Lattice N)(h:H)
    (η:ℝ)(U:Config N.val):
    (actualOldSharpRegisteredFailed432 η
      (actualOldOrdinarySignedNativeField432 N cut U h)).card=
      (actualOldSharpRegisteredFailed432 η U).card:=by
  have hh:=congrArg Finset.card (actualOldSharpRegisteredSignedFailed432 cut h η U)
  simpa using hh

end
end Step17Source.Occupied.Marked
