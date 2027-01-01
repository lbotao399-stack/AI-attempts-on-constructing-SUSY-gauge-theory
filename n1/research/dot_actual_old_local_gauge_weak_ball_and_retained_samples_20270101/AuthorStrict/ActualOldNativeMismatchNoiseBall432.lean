import ActualOldNativeMismatchFaceBall432
import ActualOldNativeRawWeakSiteParent432
noncomputable section
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:RawSite M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W:Config M.val)
variable (a:RawSite M.val→TagA)(b:Link M.val→TagB)(R:ℕ)
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Mn" => restrictActualRealMomentum (actualOrdinaryMn S step row)
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "FW(" q "," D ")" =>actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D
local notation "CW(" q "," D ")" =>actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D

theorem actualOldNativeMismatchNoiseReadFromBall432
    (q:CC C)(D K:ℕ)(hD:3*(R/step.L)+4*(K/step.L)+10≤D)(hL:step.L≤K)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPair:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRoot:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (p:BC B)(hp:(X).M (.inr p) q≠0):
    (∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (RawSite M.val)),∀i j o,∀e∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),e∈FW(q,D))∧
    (∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (RawSite M.val)),∀i o,∀e∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),e∈FW(q,D))∧
    (∀j:TagB,∀e∈actualRouteReads ((G).site p.1.1 ((G).sampleLeft p.1 j))
      (List.replicate step.L (.inl p.1.2)),e∈FW(q,D))∧
    p.1∈CW(q,D):=by
  have hLR:R/step.L≤R:=Nat.div_le_self _ _
  have hLK:K/step.L≤K:=Nat.div_le_self _ _
  have hn:nativeSupDist (toNativeSite q.1.1) (toNativeSite p.1.1)≤R/step.L:=by
    rw [actualOldNativeWeakSupSymm432]
    exact actualOldNativeWeakSameCutSupport432 Mn W (R/step.L)
      p.1.1 q.1.1 p.1.2 (registeredDoubledFace q.1.2 q.2.1) p.2 q.2.2 hp
  have hNear:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (RawSite M.val)),
      nativeSupDist (toNativeSite q.1.1) (toNativeSite y)≤R/step.L+1:=by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · omega
    · have ha:nativeSupDist (toNativeSite p.1.1) (toNativeSite (advance p.1.1 p.1.2))≤1:=by
        simpa [endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 p.1.1 [.inl p.1.2]
      exact (actualOldNativeWeakSupTriangle432 _ _ _).trans (add_le_add hn ha)
  have hSite:∀y∈({p.1.1,advance p.1.1 p.1.2}:Finset (RawSite M.val)),∀i:I,
      nativeSupDist (toNativeSite q.1.1) (nativeCenteredParent (m:=M.val) step.L ((G).site y i))
        ≤R/step.L+K/step.L+2:=by
    intro y hy i
    have h1:=hNear y hy
    have h2:nativeSupDist (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L ((G).site y i))≤K/step.L+1:=
      actualOldNativeRawSiteParentRadius432 step hNM y (T.lift i) K (hLift i)
    exact (actualOldNativeWeakSupTriangle432 (toNativeSite q.1.1) (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L ((G).site y i))).trans (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy i j o e he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q.1.1) D (R/step.L+K/step.L+2) K
      ((G).site y i) ((G).pairPath y i j o) (hSite y hy i) (hPair i j o) (by omega) e he
  · intro y hy i o e he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q.1.1) D (R/step.L+K/step.L+2) K
      ((G).site y ((G).root y)) ((G).rootPath y i o) (hSite y hy ((G).root y)) (hRoot i o) (by omega) e he
  · intro j e he
    exact actualOldNativeWeakFinePathInside432 step hNM (toNativeSite q.1.1) D (R/step.L+K/step.L+2) K
      ((G).site p.1.1 ((G).sampleLeft p.1 j)) (List.replicate step.L (.inl p.1.2))
      (hSite p.1.1 (by simp) _) (by simpa using hL) (by omega) e he
  · simp [actualOldCoarseWeakSet432]
    omega
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMismatchNoiseReadFromBall432
