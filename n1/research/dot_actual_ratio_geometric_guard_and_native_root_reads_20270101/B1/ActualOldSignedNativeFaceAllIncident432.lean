import ActualOldSignedPhysicalFaceIncident432
import ActualOldSignedNativeGroupFaceRead432

/-! Actual whole positive-face corner set under the signed
pullback chart. No choice of a corner and no distinctness
assumption (small torus corners may coincide). Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432

theorem actualOldSignedPhysicalOrientedStep432(cut:Paper.Lattice N)(h:H)
    (x:Paper.Lattice N)(i:Fin 4):
    actualFirstSignedMidSiteAt432 N h (cut+1) (x+Paper.unitStep i)=
      actualFirstSignedMidSiteAt432 N h (cut+1) x+
        (if h.2 i then Paper.unitStep (h.1 i) else -Paper.unitStep (h.1 i)):=by
  funext j
  by_cases hj:j=h.1 i
  · subst j
    by_cases hi:h.2 i <;>
      simp [actualFirstSignedMidSiteAt432,actualFirstSignedSite432,Paper.unitStep,hi,
        Pi.add_apply,Pi.sub_apply,Pi.neg_apply] <;> abel
  · have hn:h.1.symm j≠i:=fun e=>hj (by rw [←e,h.1.apply_symm_apply])
    by_cases hi:h.2 i <;> by_cases hk:h.2 (h.1.symm j) <;>
      simp [actualFirstSignedMidSiteAt432,actualFirstSignedSite432,Paper.unitStep,hi,hk,
        hj,Ne.symm hj,hn,Ne.symm hn,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] <;> abel

def actualOldNativeFaceCorner432 (f:RegisteredFace N.val)(u v:Bool):Site N.val:=
  let x:=if u then advance f.1 (orderedFaceAxis f.2 0) else f.1
  if v then advance x (orderedFaceAxis f.2 1) else x

theorem actualOldNativeFaceCornerPaper432(cut:Paper.Lattice N)(f:RegisteredFace N.val)(u v:Bool):
    siteEquiv N cut (actualOldNativeFaceCorner432 f u v)=
      siteEquiv N cut f.1+
       (if u then Paper.unitStep (orderedFaceAxis f.2 0) else 0)+
       (if v then Paper.unitStep (orderedFaceAxis f.2 1) else 0):=by
  cases u <;> cases v <;> simp [actualOldNativeFaceCorner432,advance_equal]

theorem actualOldNativeFaceIncidentCornerIff432(f:RegisteredFace N.val)(x:Site N.val):
    x∈actualOldPhysicalRegisteredFaceIncident432 f↔
      ∃u v:Bool,x=actualOldNativeFaceCorner432 f u v:=by
  classical
  simp only [actualOldPhysicalRegisteredFaceIncident432,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨false,false,rfl⟩
    · exact ⟨true,false,rfl⟩
    · exact ⟨false,true,rfl⟩
    · exact ⟨true,true,rfl⟩
  · rintro ⟨u,v,rfl⟩
    cases u <;> cases v <;> simp [actualOldNativeFaceCorner432]

/-- The physical old image corner in the unsorted transformed
axis order has bits flipped independently on negative axes. -/
theorem actualOldSignedNativeFaceCornerPaper432(cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val)(u v:Bool):
    siteEquiv N cut (actualOldSignedNativeOrientedStart432 cut h
      (actualOldNativeFaceCorner432 f u v))=
      siteEquiv N cut (actualOldSignedNativeFace432 cut h f).1+
      (if u==h.2 (orderedFaceAxis f.2 0) then Paper.unitStep (h.1 (orderedFaceAxis f.2 0)) else 0)+
      (if v==h.2 (orderedFaceAxis f.2 1) then Paper.unitStep (h.1 (orderedFaceAxis f.2 1)) else 0):=by
  rw [actualOldSignedNativeFaceLowerRead432]
  simp only [actualOldSignedNativeOrientedStart432,Equiv.apply_symm_apply,
    actualOldNativeFaceCornerPaper432,actualOldSignedPhysicalFaceLower432]
  by_cases hi:h.2 (orderedFaceAxis f.2 0) <;>
    by_cases hj:h.2 (orderedFaceAxis f.2 1) <;> cases u <;> cases v <;>
    simp [hi,hj,actualOldSignedPhysicalOrientedStep432] <;> abel

theorem actualOldSignedNativeFaceAllIncident432(cut:Paper.Lattice N)(h:H)
    (f:RegisteredFace N.val):
    (actualOldPhysicalRegisteredFaceIncident432 f).map
      (actualOldSignedNativeOrientedStartEquiv432 cut h).toEmbedding=
    actualOldPhysicalRegisteredFaceIncident432 (actualOldSignedNativeFace432 cut h f):=by
  classical
  let P:=actualOldSignedNativeOrientedStartEquiv432 cut h
  let F:=actualOldSignedNativeFace432 cut h f
  ext x
  rw [Finset.mem_map,actualOldNativeFaceIncidentCornerIff432]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,v,rfl⟩:=(actualOldNativeFaceIncidentCornerIff432 f y).mp hy
    rcases actualOldSignedPlaneOrder432 h f.2 with ⟨h0,h1⟩|⟨h0,h1⟩
    · refine ⟨u==h.2 (orderedFaceAxis f.2 0),v==h.2 (orderedFaceAxis f.2 1),?_⟩
      apply (siteEquiv N cut).injective
      rw [actualOldNativeFaceCornerPaper432,h0,h1]
      exact actualOldSignedNativeFaceCornerPaper432 cut h f u v
    · refine ⟨v==h.2 (orderedFaceAxis f.2 1),u==h.2 (orderedFaceAxis f.2 0),?_⟩
      apply (siteEquiv N cut).injective
      rw [actualOldNativeFaceCornerPaper432,h0,h1]
      exact (actualOldSignedNativeFaceCornerPaper432 cut h f u v).trans (by abel)
  · rintro ⟨u,v,rfl⟩
    rcases actualOldSignedPlaneOrder432 h f.2 with ⟨h0,h1⟩|⟨h0,h1⟩
    · let u':=u==h.2 (orderedFaceAxis f.2 0)
      let v':=v==h.2 (orderedFaceAxis f.2 1)
      refine ⟨actualOldNativeFaceCorner432 f u' v', (actualOldNativeFaceIncidentCornerIff432 f _).mpr
        ⟨u',v',rfl⟩,?_⟩
      apply (siteEquiv N cut).injective
      rw [actualOldSignedNativeFaceCornerPaper432,actualOldNativeFaceCornerPaper432,h0,h1]
      have hu:(u'==h.2 (orderedFaceAxis f.2 0))=u:=by
        unfold u';cases u <;> cases h.2 (orderedFaceAxis f.2 0) <;> rfl
      have hv:(v'==h.2 (orderedFaceAxis f.2 1))=v:=by
        unfold v';cases v <;> cases h.2 (orderedFaceAxis f.2 1) <;> rfl
      rw [hu,hv]
    · let u':=v==h.2 (orderedFaceAxis f.2 0)
      let v':=u==h.2 (orderedFaceAxis f.2 1)
      refine ⟨actualOldNativeFaceCorner432 f u' v', (actualOldNativeFaceIncidentCornerIff432 f _).mpr
        ⟨u',v',rfl⟩,?_⟩
      apply (siteEquiv N cut).injective
      rw [actualOldSignedNativeFaceCornerPaper432,actualOldNativeFaceCornerPaper432,h0,h1]
      have hu:(u'==h.2 (orderedFaceAxis f.2 0))=v:=by
        unfold u';cases v <;> cases h.2 (orderedFaceAxis f.2 0) <;> rfl
      have hv:(v'==h.2 (orderedFaceAxis f.2 1))=u:=by
        unfold v';cases u <;> cases h.2 (orderedFaceAxis f.2 1) <;> rfl
      rw [hu,hv]
      abel

end
end Step17Source.Occupied.Marked
