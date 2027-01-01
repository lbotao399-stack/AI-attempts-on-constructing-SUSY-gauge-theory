import ActualOldNativeScheduledRawMismatchContour432
import ActualOldNativeWeakCutSupport432
noncomputable section
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "FW(" q "," D ")" =>actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D
local notation "CW(" q "," D ")" =>actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S (ActualOrdinaryRowConstants.σfine row)
  (ActualOrdinaryRowConstants.cdfine row) (ActualOrdinaryRowConstants.fineRoot row))
local notation "Ellc" => restrictActualRealMomentum (actualEllSymbol O (ActualOrdinaryRowConstants.σout row)
  (ActualOrdinaryRowConstants.cdout row) (ActualOrdinaryRowConstants.outRoot row))

theorem actualOldNativeMismatchFineReadFromBall432(hNM:N.val=step.L*M.val)
    (q:CC C)(D:ℕ)(hD:3*(R/step.L)+10≤D)(hRf:Rf≤R)(p:FC F)(hp:(X).M (.inl p) q≠0):
    (∀e∈actualRouteReads p.1.1
      (physicalPlaquetteRoute (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)),e∈FW(q,D))∧
    (∀z:LiftVector,(canonicalRoute z).length≤Rf→∀e∈actualRouteReads p.1.1 (canonicalRoute z),e∈FW(q,D))∧
    (∀j:F×Fin 3,(X).ell (p.1,p.2.2) j≠0→∀e∈actualRouteReads j.1.1
      (physicalPlaquetteRoute (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1)),e∈FW(q,D)):=by
  have hLR:R/step.L≤R:=Nat.div_le_self _ _
  have hfr:Rf/step.L≤R/step.L:=Nat.div_le_div_right hRf
  have h4:4/step.L≤4:=Nat.div_le_self _ _
  have hNear:nativeSupDist (toNativeSite q.1.1) (nativeCenteredParent (m:=M.val) step.L p.1.1)≤R/step.L+1:=by
    rw [actualOldNativeWeakSupSymm432]
    exact actualOldNativeWeakMixedCutSupport432 step S row Ubar R p.1.1 q.1.1
      (registeredDoubledFace p.1.2 p.2.1) (registeredDoubledFace q.1.2 q.2.1) p.2.2 q.2.2 hp
  refine ⟨?_,?_,?_⟩
  · intro e he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q.1.1) D (R/step.L+1) 4
      p.1.1 _ hNear (by simp [physicalPlaquetteRoute]) (by omega) e he
  · intro z hz e he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q.1.1) D (R/step.L+1) Rf
      p.1.1 _ hNear hz (by omega) e he
  · intro j hj e he
    have h1:nativeSupDist (toNativeSite p.1.1) (toNativeSite j.1.1)≤R:=
      actualOldNativeWeakSameCutSupport432 Ell U R p.1.1 j.1.1 p.1.2 j.1.2 p.2.2 j.2 hj
    have h2:=actualOldNativeWeakCenteredParentDist432 step hNM R p.1.1 j.1.1 h1
    have h3:nativeSupDist (toNativeSite q.1.1) (nativeCenteredParent (m:=M.val) step.L j.1.1)≤2*(R/step.L+1):=
      (actualOldNativeWeakSupTriangle432 (toNativeSite q.1.1) (nativeCenteredParent (m:=M.val) step.L p.1.1) (nativeCenteredParent (m:=M.val) step.L j.1.1)).trans (by omega)
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q.1.1) D (2*(R/step.L+1)) 4
      j.1.1 _ h3 (by simp [physicalPlaquetteRoute]) (by omega) e he

theorem actualOldNativeMismatchCoarseReadFromBall432(q:CC C)(D:ℕ)(hD:3*(R/step.L)+10≤D)
    (hRc:Rc≤R/step.L):
    (∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈CW(q,D))∧
    (∀z:LiftVector,(canonicalRoute z).length≤Rc→∀e∈actualRouteReads q.1.1 (canonicalRoute z),e∈CW(q,D))∧
    (∀j:C×Fin 3,(X).ellc (q.1,q.2.2) j≠0→∀e∈actualRouteReads j.1.1
      (physicalPlaquetteRoute (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1)),e∈CW(q,D)):=by
  have hLR:R/step.L≤R:=Nat.div_le_self _ _
  classical
  have hstart:nativeSupDist (toNativeSite q.1.1) (toNativeSite q.1.1)≤0:=by
    apply Nat.find_min' (existsRadius _ _)
    exact ⟨0,by funext i;simp [torusShift],by intro i;simp⟩
  refine ⟨?_,?_,?_⟩
  · intro e he
    exact actualOldNativeWeakCoarsePathInside432 (toNativeSite q.1.1) D 0 4 q.1.1 _
      hstart (by simp [physicalPlaquetteRoute]) (by omega) e he
  · intro z hz e he
    exact actualOldNativeWeakCoarsePathInside432 (toNativeSite q.1.1) D 0 Rc q.1.1 _
      hstart hz (by omega) e he
  · intro j hj e he
    have h1:nativeSupDist (toNativeSite q.1.1) (toNativeSite j.1.1)≤R/step.L:=
      actualOldNativeWeakSameCutSupport432 Ellc W (R/step.L) q.1.1 j.1.1 q.1.2 j.1.2 q.2.2 j.2 hj
    exact actualOldNativeWeakCoarsePathInside432 (toNativeSite q.1.1) D (R/step.L) 4 j.1.1 _
      h1 (by simp [physicalPlaquetteRoute]) (by omega) e he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchFineReadFromBall432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchCoarseReadFromBall432
