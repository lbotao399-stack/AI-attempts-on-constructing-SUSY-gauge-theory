import ActualOldCenteredMismatchNumericFromContour432
import ActualOldWeakDefectGeometryFromBall432

/-! Actual fine/coarse direct and secondary E1 local read packets from the
same common weak ball. No numerical row/hSmall hypothesis. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
variable (steps:List ActualOrdinaryHistoryStep){step:ActualOrdinaryHistoryStep}(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable {hNM:N.val=step.L*M.val}{cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box" => Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G0" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (U Ubar:Config N.val)(W:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Q" => rawPredictor432 G0 U a b hδQ
variable (v:ActualPhysicalRowScalars)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R

theorem actualOldMismatchFineReadFromWeakBall432(q:CC C)(D:ℕ)(hD:3*R+10≤D)
    (hRf:Rf≤R)(p:FC F)(hp:X.M (.inl p) q≠0):
    ActualOldMismatchFineRowRead432 steps row T cutC axialDecode member decode δF δQ Cn hδQ
      U Ubar W a b v R Rf (actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D) p:=by
  have hLR:R/step.L≤R:=Nat.div_le_self _ _
  have hfr:Rf/step.L≤Rf:=Nat.div_le_self _ _
  have h4:4/step.L≤4:=Nat.div_le_self _ _
  have hNear:nativeSupDist (toNativeSite q.1.1) (nativeCenteredParent (m:=M.val) step.L p.1.1)≤R/step.L+1:=by
    rw [nativeSupSymm]
    exact actualOldRegisteredMfSupport432 S step row Ubar R p.1.1 q.1.1
      (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2 hp
  constructor
  · intro e he
    exact actualOldFineWeakSetPathInside432 step.L step.hL hNM (toNativeSite q.1.1)
      D (R/step.L+1) 4 p.1.1 _ hNear (by simp [physicalPlaquetteRoute]) (by omega) e he
  · intro z hz e he
    exact actualOldFineWeakSetPathInside432 step.L step.hL hNM (toNativeSite q.1.1)
      D (R/step.L+1) Rf p.1.1 (canonicalRoute z) hNear hz (by omega) e he
  · intro j hj e he
    have h1:nativeSupDist (toNativeSite p.1.1) (toNativeSite j.1.1)≤R:=
      actualOldCanonicalGaugeCoefficientSupport432 _ U cutF R p.1.1 j.1.1
        p.1.2 j.1.2 p.2.2 j.2 hj
    have h2:=actualOldCenteredParentDist432 step.L R step.hL hNM p.1.1 j.1.1 h1
    have h3:nativeSupDist (toNativeSite q.1.1) (nativeCenteredParent (m:=M.val) step.L j.1.1)
        ≤2*(R/step.L+1):=(nativeSupTriangle _ _ _).trans (by omega)
    exact actualOldFineWeakSetPathInside432 step.L step.hL hNM (toNativeSite q.1.1)
      D (2*(R/step.L+1)) 4 j.1.1 _ h3 (by simp [physicalPlaquetteRoute]) (by omega) e he

theorem actualOldMismatchCoarseReadFromWeakBall432(q:CC C)(D:ℕ)(hD:3*R+10≤D)
    (hRc:Rc≤R/step.L):
    ActualOldMismatchCoarseRowRead432 steps row T cutC axialDecode member decode δF δQ Cn hδQ
      U Ubar W a b v R Rc (actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D) q:=by
  have hLR:R/step.L≤R:=Nat.div_le_self _ _
  have hstart:nativeSupDist (toNativeSite q.1.1) (toNativeSite q.1.1)≤0:=by simp [nativeSupSelf]
  constructor
  · intro e he
    exact actualOldCoarseWeakSetPathInside432 (toNativeSite q.1.1) D 0 4 q.1.1 _
      hstart (by simp [physicalPlaquetteRoute]) (by omega) e he
  · intro z hz e he
    exact actualOldCoarseWeakSetPathInside432 (toNativeSite q.1.1) D 0 Rc q.1.1 (canonicalRoute z)
      hstart hz (by omega) e he
  · intro j hj e he
    have h1:nativeSupDist (toNativeSite q.1.1) (toNativeSite j.1.1)≤R/step.L:=
      actualOldCanonicalGaugeCoefficientSupport432 _ W cutC (R/step.L) q.1.1 j.1.1
        q.1.2 j.1.2 q.2.2 j.2 hj
    exact actualOldCoarseWeakSetPathInside432 (toNativeSite q.1.1) D (R/step.L) 4 j.1.1 _
      h1 (by simp [physicalPlaquetteRoute]) (by omega) e he

end
end Step17Source.Occupied.Marked
