import ActualOldSignedNativeFaceAllIncident432
import ActualOldSignedNativeParentRadius432
import OriginalActualOutputBadMagnitudeCoverage851

/-! Actual final output flags as the full union of all true
incident vertices of all strict failed positive output
faces. Signed chart → common physical reference convention.
No inference of incoming selected owner masks. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOwnerAllFlaggedMagnitude851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432
variable {n:ℕ}[NeZero n]{F B K:Type}
variable (X0 Xh:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
variable (cut:Paper.Lattice N)(h:H)
variable (hX0:∀q,X0.cx q=q.1 ∧ X0.cμ q=orderedFaceAxis q.2 0 ∧ X0.cν q=orderedFaceAxis q.2 1)
variable (hXh:∀q,Xh.cx q=q.1 ∧ Xh.cμ q=orderedFaceAxis q.2 0 ∧ Xh.cν q=orderedFaceAxis q.2 1)
variable (ht:Xh.tc=X0.tc)(hV:Xh.V=actualOldOrdinarySignedNativeField432 N cut X0.V h)
local notation "PF"=>actualOldSignedNativeFaceEquiv432 cut h
local notation "PS"=>actualOldSignedNativeOrientedStartEquiv432 cut h
local notation "g"=>actualOldNativeSignedCoord432 (m:=N.val) h
local notation "BadF" X=>flaggedOutputSet X (Finset.univ:Finset (RegisteredFace N.val))

theorem actualOldSignedActualFailedOutputFaces432:
    (BadF Xh).map PF.toEmbedding=BadF X0:=by
  classical
  ext q
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    simp only [flaggedOutputSet,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
    rw [←ht,←actualOldRegisteredInputSignedChord432 X0 Xh cut h hX0 hXh hV p]
    exact hp
  · intro hq
    refine ⟨PF.symm q,?_,PF.apply_symm_apply q⟩
    simp only [flaggedOutputSet,Finset.mem_filter,Finset.mem_univ,true_and] at hq ⊢
    rw [ht,actualOldRegisteredInputSignedChord432 X0 Xh cut h hX0 hXh hV,
      show actualOldSignedNativeFace432 cut h (PF.symm q)=q from PF.apply_symm_apply q]
    exact hq

/-- The literal output incident roster on a registered face
contains exactly the physical lower base and its three corners,
mapped to the native coarse coordinate type. -/
theorem actualOldRegisteredOutputIncidentEq432
    (X:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
    (hX:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (q:RegisteredFace N.val):
    outputFaceIncident X q=(actualOldPhysicalRegisteredFaceIncident432 q).image toNativeSite:=by
  obtain ⟨hx,hi,hj⟩:=hX q
  simp [outputFaceIncident,hx,hi,hj,actualOldPhysicalRegisteredFaceIncident432]

theorem actualOldSignedActualOutputIncidentMove432(q:RegisteredFace N.val):
    (outputFaceIncident Xh q).image g=outputFaceIncident X0 (PF q):=by
  classical
  rw [actualOldRegisteredOutputIncidentEq432 Xh hXh,actualOldRegisteredOutputIncidentEq432 X0 hX0]
  rw [Finset.image_image]
  have hG:∀x:Site N.val,g(toNativeSite x)=toNativeSite(PS x):=
    fun x=>(actualOldNativeSignedCoordRead432 cut h x).symm
  simp_rw [Function.comp_apply,hG]
  rw [←actualOldSignedNativeFaceAllIncident432 cut h q]
  simp [Finset.image_map,Function.comp_def]

theorem actualOldSignedActualOutputBadMove432:
    (actualOutputBadSites Xh).image g=actualOutputBadSites X0:=by
  classical
  unfold actualOutputBadSites
  rw [Finset.image_biUnion]
  rw [←actualOldSignedActualFailedOutputFaces432 X0 Xh cut h hX0 hXh ht hV]
  rw [Finset.biUnion_map]
  apply Finset.biUnion_congr rfl
  intro q hq
  exact actualOldSignedActualOutputIncidentMove432 X0 Xh cut h hX0 hXh q

/-- The final output-only actual good/disjoint mask is
preserved by the physical signed map, using the already
computed actual output Bad rosters. This is separate from
incoming tests and the actual selected local Γ structure. -/
theorem actualOldSignedActualOutputBadDisjoint432(S:Finset (NativeSite N.val)):
    Disjoint (actualOutputBadSites Xh) S↔Disjoint (actualOutputBadSites X0) (S.image g):=by
  classical
  rw [←actualOldSignedActualOutputBadMove432 X0 Xh cut h hX0 hXh ht hV]
  have hg:Function.Injective g:=by
    intro x y he
    funext i
    have hh:=congrFun he (h.1 i)
    by_cases hi:h.2 i <;> simpa [actualOldNativeSignedCoord432,hi] using hh
  rw [Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · intro hd x hx hy
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hy
    exact hd hu (hg he ▸ hv)
  · intro hd x hx hy
    exact hd (Finset.mem_image.mpr ⟨x,hx,rfl⟩) (Finset.mem_image.mpr ⟨x,hy,rfl⟩)

end
end Step17Source.Occupied.Marked
