import ActualOldSignedNativeParentRadius432
import ActualOldSignedNativeGroupFaceRead432
import ActualOldRegisteredFineBoxRoster432
import ActualOldRegisteredCoarseBoundaryFrame432
import ActualOldOwnerProfileFactors432
import ActualOldLocalChosenAnchorClosure432

/-! Physical anchor of each actual signed Box fine face or boundary bond
lies among the true projected incident vertices of its positive stored
physical key. This is the location used by original chosen seed/profile
query; no substitution of lower face for the energy anchor. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (X0:I)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:H)
variable (hFine:∀q,X0.fx q=q.1 ∧ X0.fμ q=orderedFaceAxis q.2 0 ∧ X0.fν q=orderedFaceAxis q.2 1)
variable (hBond:∀q,X0.bond q=q)

theorem actualOldSignedFineOrientedIncident432(L:ℕ)(p:F):
    actualOldSignedFineAnchor432 (M:=M) L cutF h p.1∈
      physicalFineIncident X0 L (actualOldSignedNativeFace432 cutF h p):=by
  let f:=actualOldSignedNativeFace432 cutF h p
  have hm:=actualOldSignedNativeFaceIncident432 cutF h p
  simp only [actualOldPhysicalRegisteredFaceIncident432,Finset.mem_insert,Finset.mem_singleton] at hm
  unfold actualOldSignedFineAnchor432 physicalFineIncident
  rw [(hFine f).1,(hFine f).2.1,(hFine f).2.2]
  rcases hm with hh|hh|hh|hh <;> simp [f,hh]

theorem actualOldSignedNoiseOrientedIncident432(b:B):
    actualOldSignedCoarseAnchor432 cutC h b.1∈
      physicalNoiseIncident X0 (actualOldOrdinarySignedNativeStored432 cutC h b):=by
  let e:=actualOldOrdinarySignedNativeStored432 cutC h b
  unfold actualOldSignedCoarseAnchor432 physicalNoiseIncident
  rw [hBond e]
  by_cases hb:h.2 b.2
  · have hh:e.1=actualOldSignedNativeOrientedStart432 cutC h b.1:=by
      simp [e,actualOldSignedNativeStoredStart432,hb]
    simp [e,hh]
  · have hh:advance e.1 e.2=actualOldSignedNativeOrientedStart432 cutC h b.1:=by
      apply (siteEquiv M cutC).injective
      rw [advance_equal,actualOldSignedNativeStoredAxis432,actualOldSignedNativeStoredStart432]
      simp [hb]
    simp [e,←hh]

theorem actualOldSignedFineBoxAnchorDist432(L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (hodd:2*((L-1)/2)=L-1)(f:C)(p:F)(hp:p∈actualOldRegisteredFineBox432 L R f):
    dist (actualOldSignedCoarseAnchor432 cutC h f.1)
      (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤(R:ℝ):=by
  have hs:= (Finset.mem_filter.mp hp).2
  unfold actualOldSignedCoarseAnchor432 actualOldSignedFineAnchor432
  rw [actualOldSignedNativeCoordRead432 cutC h,actualOldSignedNativeCenteredParent432 L hL hNM hodd]
  change (nativeSupDist (actualOldNativeSignedCoord432 h (toNativeSite f.1))
      (actualOldNativeSignedCoord432 h (nativeCenteredParent (m:=M.val) L p.1)):ℝ)≤_
  exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans (by rwa [nativeSupSymm])

theorem actualOldSignedBoundaryCornerDist432(f:C)(k:Fin 4):
    dist (actualOldSignedCoarseAnchor432 cutC h f.1)
      (actualOldSignedCoarseAnchor432 cutC h (actualOldCoarseBoundaryVertex432 f k))≤2:=by
  have hinc:actualOldCoarseBoundaryVertex432 f k∈actualOldPhysicalRegisteredFaceIncident432 f:=by
    fin_cases k <;> simp [actualOldCoarseBoundaryVertex432,actualOldPhysicalRegisteredFaceIncident432]
  have hd:=actualOldPhysicalFaceIncidentDistance432 f _ hinc
  unfold actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCoordRead432 cutC h,actualOldSignedNativeCoordRead432 cutC h]
  exact (show dist (actualOldNativeSignedCoord432 h (toNativeSite f.1))
      (actualOldNativeSignedCoord432 h (toNativeSite (actualOldCoarseBoundaryVertex432 f k)))≤
      dist (toNativeSite f.1) (toNativeSite (actualOldCoarseBoundaryVertex432 f k)) by
      exact_mod_cast actualOldNativeSignedDistUpper432 h _ _).trans hd

theorem actualOldSignedBoundaryNoiseDist432(f:C)(b:B)(hb:b∈actualOldCoarseBoundarySet432 f):
    dist (actualOldSignedCoarseAnchor432 cutC h f.1)
      (actualOldSignedCoarseAnchor432 cutC h b.1)≤2:=by
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hb
  rw [←actualOldBoundaryStoredStartCorner432 f k]
  exact actualOldSignedBoundaryCornerDist432 cutC h f (actualOldBoundaryStartCorner432 k)

end
end Step17Source.Occupied.Marked
