import ActualOldRawPatchFaceBoxPrice432
import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstMIDRawSharedProtectedFrameL1_432
import Step05ActualFirstMIDRawSharedInternalEdgeEquiv432
import Step05ActualFirstMIDRawSharedPairTotalL1_432

/-! Exact first MID specialization of the old one-grid geometric proof. Only the genuine actual first lifted site table T and its raw predictor geometry are used; no old numerical copied table is supplied. Source-only, unreplayed. -/
/-! Literal RawGeo original fallback eligibility FACE sum
is a subset of the exact positive physical enlarged coarse
Box, through its true lifted four vertices. No numerical
weak branch or fake extra incident face. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Lift" => T.lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM axialDecode member decode δF δQ Cn
local notation "C" => RegisteredFace M.val
local notation "F" => RegisteredFace N.val
local notation "RF" => ActualOldRawPatchFace432 Lift
variable (p:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)

def actualFirstMIDRawPatchPhysicalFace432(y:Site M.val)(q:RF):F:=
  ((G.face y q).1,actualOldSortedFacePlane432 q.val.2.1 q.val.2.2 q.property.1)

theorem actualFirstMIDRawPatchPhysicalFaceInjective432
    (y:Site M.val)(hSite:Function.Injective (G.site y)):
    Function.Injective (actualFirstMIDRawPatchPhysicalFace432 T axialDecode member decode δF δQ Cn y):=by
  intro q q' h
  apply Subtype.ext
  apply Prod.ext
  · exact hSite (congrArg Prod.fst h)
  · apply Prod.ext
    · have he:=congrArg (fun f:F=>orderedFaceAxis f.2 0) h
      simpa [actualFirstMIDRawPatchPhysicalFace432,actualOldSortedFacePlaneAxis432] using he
    · have he:=congrArg (fun f:F=>orderedFaceAxis f.2 1) h
      simpa [actualFirstMIDRawPatchPhysicalFace432,actualOldSortedFacePlaneAxis432] using he

theorem actualFirstMIDRawPatchPhysicalFaceBox432
    (hp:0<p)(K:ℕ)(hLarge:p+2*step.L≤K*step.L)(f:C)(k:Fin 4)(q:RF):
    actualFirstMIDRawPatchPhysicalFace432 T axialDecode member decode δF δQ Cn
      (actualOldCoarseBoundaryVertex432 f k) q∈actualOldRegisteredFineBox432 step.L (K+2) f:=by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_univ _
  · let x:=eP q.val.1
    let a:=actualOldCoarseBoxPatchEmbed432 p step.L (actualOldCoarseBoxCornerBits432 f k) x
    have he:((G.face (actualOldCoarseBoundaryVertex432 f k) q).1)=
      actualOldFramePatchSite432 (fineCenter step.L step.hL hNM f.1) (p+2*step.L) a:=by
      rw [actualOldCoarseBoxPatchSite432 p step.L hp step.hL hNM f k x]
      unfold actualOldFramePatchSite432
      rw [hLift]
      rfl
    change nativeSupDist (nativeCenteredParent (m:=M.val) step.L ((G.face _ q).1)) _≤K+2
    rw [he]
    exact actualOldCoarseBoxParentRadius432 step.L (p+2*step.L) K step.hL hNM hLarge f.1 a

theorem actualFirstMIDRawPatchFaceBoxPrice432
    (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=RegisteredBond M.val)(C:=C)(K:=RegisteredComplement M.val))
    (hFine:∀q,X.fx q=q.1 ∧ X.fμ q=orderedFaceAxis q.2 0 ∧ X.fν q=orderedFaceAxis q.2 1)
    (hp:0<p)(K:ℕ)(hLarge:p+2*step.L≤K*step.L)(f:C)(k:Fin 4)
    (hSite:Function.Injective (G.site (actualOldCoarseBoundaryVertex432 f k))):
    let y:=actualOldCoarseBoundaryVertex432 f k
    (∑q:RF,chord (plaquetteGroup X.U (G.face y q).1 (G.face y q).2.1 (G.face y q).2.2))≤
      ∑q∈actualOldRegisteredFineBox432 step.L (K+2) f,chord (X.fineGroup q):=by
  classical
  dsimp only
  let y:=actualOldCoarseBoundaryVertex432 f k
  let e:=actualFirstMIDRawPatchPhysicalFace432 T axialDecode member decode δF δQ Cn y
  have hsub:Finset.univ.image e⊆actualOldRegisteredFineBox432 step.L (K+2) f:=by
    intro q hq
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hq
    exact actualFirstMIDRawPatchPhysicalFaceBox432 T axialDecode member decode δF δQ Cn
      p eP hLift hp K hLarge f k a
  have hread:∀q:RF,chord (plaquetteGroup X.U (G.face y q).1 (G.face y q).2.1 (G.face y q).2.2)=
      chord (X.fineGroup (e q)):=by
    intro q
    simp [Input.fineGroup,e,hFine,actualFirstMIDRawPatchPhysicalFace432,
      actualOldSortedFacePlaneAxis432,actualFirstRawMIDTaggedGeometry432]
  simp_rw [hread]
  rw [←Finset.sum_image]
  · exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Real.sqrt_nonneg _)
  · exact fun _ _ _ _ hh=>actualFirstMIDRawPatchPhysicalFaceInjective432 T axialDecode member decode δF δQ Cn y hSite hh

end Step17Source.Occupied.Marked
