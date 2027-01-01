import ActualOldWeakMismatchFaceGeometryFromBall432
import ActualOldReverseRawPredictorSharedLiftGeometry432

/-! Exact raw tagged bond local read packet from actual complete lifted
patch lengths and the same common weak ball. Original tag decode and
pair inverse/self path identities are retained, no second minimizer. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualReplicaParent851
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (steps:List ActualOrdinaryHistoryStep){step:ActualOrdinaryHistoryStep}(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable {hNM:N.val=step.L*M.val}{cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
variable (cutC:Paper.Lattice M)
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Nonempty TagB][Fintype TagB]
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G0" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (U Ubar:Config N.val)(W:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Q" => rawPredictor432 G0 U a b hδQ
variable (v:ActualPhysicalRowScalars)(R:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R

theorem actualOldRawSiteParentRadius432(y:Site M.val)(i:I)(K:ℕ)
    (hLift:(canonicalRoute (P.lift i)).length≤K):
    nativeSupDist (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L (G0.site y i))≤K/step.L+1:=by
  have hcenter:nativeCenteredParent (m:=M.val) step.L (fineCenter step.L step.hL hNM y)=toNativeSite y:=by
    have hh:=congrArg toNativeSite (fineCenterParent step.L step.hL hNM y)
    simpa [physicalParent,toNativeSite_fromNativeSite] using hh
  rw [←hcenter]
  exact actualOldCenteredParentDist432 step.L K step.hL hNM _ _
    ((actualOldStoredPathEndpointRadius432 _ (canonicalRoute (P.lift i))).trans hLift)

theorem actualOldMismatchRawReadFromWeakBall432(q:CC C)(D K:ℕ)(hD:3*R+4*K+8≤D)
    (hL:step.L≤K)(p:BC B)(hp:X.M (.inr p) q≠0)
    (rev:FrameOrder≃FrameOrder)
    (hLift:∀i:I,(canonicalRoute (P.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (P.lift j-P.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (P.lift i)).length≤K)
    (hReverse:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),∀i j o,
      rawPair432 G0 U y j i (rev o)=(rawPair432 G0 U y i j o)⁻¹)
    (hSelf:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),∀i o,rawPair432 G0 U y i i o=1)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,
      member p.1 (decode p.1 d)=P.member d):
    ActualOldMismatchRawBondPhysicalRead432 T axialDecode member decode δF δQ Cn U
      (actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D)
      (actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D) K rev p.1:=by
  have hLR:R/step.L≤R:=Nat.div_le_self _ _
  have hLK:K/step.L≤K:=Nat.div_le_self _ _
  have hn:nativeSupDist (toNativeSite q.1.1) (toNativeSite p.1.1)≤R/step.L:=by
    rw [nativeSupSymm]
    exact actualOldCanonicalGaugeCoefficientSupport432 _ W cutC (R/step.L)
      p.1.1 q.1.1 p.1.2 (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2 hp
  have hNear:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),
      nativeSupDist (toNativeSite q.1.1) (toNativeSite y)≤R/step.L+1:=by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · omega
    · have ha:nativeSupDist (toNativeSite p.1.1) (toNativeSite (advance p.1.1 p.1.2))≤1:=by
        simpa [endSigned,stepEnd] using
          actualOldStoredPathEndpointRadius432 p.1.1 [.inl p.1.2]
      exact (nativeSupTriangle _ _ _).trans (add_le_add hn ha)
  have hSite:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (Site M.val)),∀i:I,
      nativeSupDist (toNativeSite q.1.1) (nativeCenteredParent (m:=M.val) step.L (G0.site y i))
        ≤R/step.L+K/step.L+2:=by
    intro y hy i
    have h1:=hNear y hy
    have h2:=actualOldRawSiteParentRadius432 T axialDecode member decode δF δQ Cn y i K (hLift i)
    exact (nativeSupTriangle _ _ _).trans (by omega)
  constructor
  · exact hReverse
  · exact hSelf
  · intro y hy i j o; exact hPair i j o
  · intro y hy i o; exact hRoot i o
  · intro y hy i j o f hf
    exact actualOldFineWeakSetPathInside432 step.L step.hL hNM (toNativeSite q.1.1)
      D (R/step.L+K/step.L+2) K (G0.site y i) (G0.pairPath y i j o)
      (hSite y hy i) (hPair i j o) (by omega) f hf
  · intro y hy i o f hf
    exact actualOldFineWeakSetPathInside432 step.L step.hL hNM (toNativeSite q.1.1)
      D (R/step.L+K/step.L+2) K (G0.site y (G0.root y)) (G0.rootPath y i o)
      (hSite y hy (G0.root y)) (hRoot i o) (by omega) f hf
  · intro j f hf
    exact actualOldFineWeakSetPathInside432 step.L step.hL hNM (toNativeSite q.1.1)
      D (R/step.L+K/step.L+2) K (G0.site p.1.1 (G0.sampleLeft p.1 j))
      (List.replicate step.L (.inl p.1.2)) (hSite p.1.1 (by simp) _) (by simpa using hL)
      (by omega) f hf
  · simp [actualOldCoarseWeakSet432]
    omega
  · exact hMember

end
end Step17Source.Occupied.Marked
