import ActualOldNativeAffineSignedPlaquetteChord432
import ActualOldNativeSignedAffineCoordinateInverse432
import ActualOldRegisterPositiveRowsUnified432

/-! True positive registered physical face corresponding to an actual
signed H face. The lower corner accounts for each negative axis.
The signed anchor is one of the four actual incident vertices. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "H" => ActualOldNativeAffineChannel432

theorem actualOldNativeOrderedFaceAxes432 (I:HistTwo):
    I.val={orderedFaceAxis I 0,orderedFaceAxis I 1}:=by
  classical
  obtain ⟨a,b,hab,h⟩:=Finset.card_eq_two.mp I.property
  have hmin: a<b ∨ b<a:=lt_or_gt_of_ne hab
  rcases hmin with hab|hba
  · have hv:orderedFaceAxis I 0=a:=by simp [orderedFaceAxis,h,hab.le]
    have hw:orderedFaceAxis I 1=b:=by simp [orderedFaceAxis,h,hab.le]
    rw [h,hv,hw]
  · have hv:orderedFaceAxis I 0=b:=by simp [orderedFaceAxis,h,hba.le]
    have hw:orderedFaceAxis I 1=a:=by simp [orderedFaceAxis,h,hba.le]
    rw [h,hv,hw]
    ext x; simp [or_comm]

theorem actualOldNativeOrderedFaceAxesNe432(I:HistTwo):
    orderedFaceAxis I 0≠orderedFaceAxis I 1:=by
  intro h
  have hc:=I.property
  rw [actualOldNativeOrderedFaceAxes432 I,h] at hc
  simp at hc

def actualOldNativeAffineFaceLabel432(h:H)(I:HistTwo):HistTwo:=
  ⟨I.val.map h.1.toEmbedding,by rw [Finset.card_map]; exact I.property⟩

theorem actualOldNativeAffineFaceLabelInjective432(h:H):
    Function.Injective (actualOldNativeAffineFaceLabel432 h):=by
  intro I J he
  apply Subtype.ext
  have hh:=congrArg Subtype.val he
  exact Finset.map_injective h.1.toEmbedding hh

def actualOldNativeAffineRegisteredFace432(h:H)(f:RegisteredFace n):RegisteredFace n:=
  (actualOldNativeAffineSignedLower432 h f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1),
    actualOldNativeAffineFaceLabel432 h f.2)

theorem actualOldNativeAffineSignedLowerInjective432(h:H)(i j:Fin 4):
    Function.Injective (fun x:Site n=>actualOldNativeAffineSignedLower432 h x i j):=by
  intro x y he
  have hs:actualOldNativeAffineSignedSite432 h x=actualOldNativeAffineSignedSite432 h y:=by
    unfold actualOldNativeAffineSignedLower432 at he
    by_cases hi:h.2 i=true <;> by_cases hj:h.2 j=true
    · simpa [hi,hj] using he
    · have h0:=congrArg (fun z=>advance z (h.1 j)) he
      simpa [hi,hj,advance_retreat] using h0
    · have h0:=congrArg (fun z=>advance z (h.1 i)) he
      simpa [hi,hj,advance_retreat] using h0
    · have h0:=congrArg (fun z=>advance (advance z (h.1 j)) (h.1 i)) he
      simpa [hi,hj,advance_retreat] using h0
  have hh:=congrArg (actualOldNativeAffineSignedSiteInv432 h) hs
  simpa only [actualOldNativeAffineSignedSiteInvLeft432] using hh

theorem actualOldNativeAffineRegisteredFaceInjective432(h:H):
    Function.Injective (actualOldNativeAffineRegisteredFace432 (n:=n) h):=by
  rintro ⟨x,I⟩ ⟨y,J⟩ he
  have hI: I=J:=actualOldNativeAffineFaceLabelInjective432 h
    (congrArg Prod.snd he)
  subst J
  have hx:=actualOldNativeAffineSignedLowerInjective432 h (orderedFaceAxis I 0)
    (orderedFaceAxis I 1) (congrArg Prod.fst he)
  change x=y at hx
  subst y; rfl

def actualOldNativeAffineRegisteredFaceEquiv432(h:H):RegisteredFace n≃RegisteredFace n:=
  Equiv.ofBijective _ ⟨actualOldNativeAffineRegisteredFaceInjective432 h,
    Finite.injective_iff_surjective.mp (actualOldNativeAffineRegisteredFaceInjective432 h)⟩

theorem actualOldNativeAffineFaceLabelAxes432(h:H)(I:HistTwo):
    let J:=actualOldNativeAffineFaceLabel432 h I
    (orderedFaceAxis J 0=h.1 (orderedFaceAxis I 0) ∧
     orderedFaceAxis J 1=h.1 (orderedFaceAxis I 1)) ∨
    (orderedFaceAxis J 0=h.1 (orderedFaceAxis I 1) ∧
     orderedFaceAxis J 1=h.1 (orderedFaceAxis I 0)):=by
  intro J
  have hI: J.val={h.1 (orderedFaceAxis I 0),h.1 (orderedFaceAxis I 1)}:=by
    change I.val.map h.1.toEmbedding=_
    rw [actualOldNativeOrderedFaceAxes432 I]
    simp only [Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply]
  have hJ:=actualOldNativeOrderedFaceAxes432 J
  have h0:orderedFaceAxis J 0∈J.val:=by rw [hJ]; simp
  have h1:orderedFaceAxis J 1∈J.val:=by rw [hJ]; simp
  rw [hI] at h0 h1
  simp only [Finset.mem_insert,Finset.mem_singleton] at h0 h1
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · exact False.elim (actualOldNativeOrderedFaceAxesNe432 J (h0.trans h1.symm))
  · exact Or.inl ⟨h0,h1⟩
  · exact Or.inr ⟨h0,h1⟩
  · exact False.elim (actualOldNativeOrderedFaceAxesNe432 J (h0.trans h1.symm))

theorem actualOldNativeAffineRegisteredFaceChord432(h:H)(U:Config n)(f:RegisteredFace n):
    let q:=actualOldNativeAffineRegisteredFaceEquiv432 h f
    chord (plaquetteGroup (actualOldNativeAffineSignedField432 U h) f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))=
      chord (plaquetteGroup U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)):=by
  intro q
  change chord _=chord (plaquetteGroup U (actualOldNativeAffineSignedLower432 h f.1
      (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))
    (orderedFaceAxis (actualOldNativeAffineFaceLabel432 h f.2) 0)
    (orderedFaceAxis (actualOldNativeAffineFaceLabel432 h f.2) 1))
  rw [actualOldNativeAffineSignedPlaquetteChord432]
  rcases actualOldNativeAffineFaceLabelAxes432 h f.2 with ⟨h0,h1⟩|⟨h0,h1⟩
  · rw [h0,h1]
  · rw [h0,h1,actualOldNativeAffinePlaquetteSwapChord432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineRegisteredFaceEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineFaceLabelAxes432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineRegisteredFaceChord432
