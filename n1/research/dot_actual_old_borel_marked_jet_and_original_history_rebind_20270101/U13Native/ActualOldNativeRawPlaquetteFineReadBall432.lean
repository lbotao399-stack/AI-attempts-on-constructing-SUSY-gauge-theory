import ActualOldNativeFinePlaquetteEndpointGeometry432
import ActualOldNativeRawSharedSiteGeometry432

/-! Complete actual physical raw predictor read geometry for all
four stored coarse bonds of one true signed plaquette. One common
fine centre and ordinary native radius 2L+2K+2 covers all pair,
root, axial, sample-line, and actual patch edge/face reads.
No gauge or numerical weakness is inferred here. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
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
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "distFine(" x "," f ")" => nativeSupDist
  (toNativeSite (fineCenter step.L step.hL hNM x)) (toNativeSite f)

theorem actualOldNativeRawPlaquetteFineReadBall432
    (x:RawSite M.val)(i j:Fin 4)(K:ℕ)(hL2:2≤step.L)(hLK:step.L≤K)
    (hLift:∀u:I,(canonicalRoute (T.lift u)).length≤K)
    (hPair:∀u v o,(actualOrderedLiftRoute o (T.lift v-T.lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o (T.lift u)).length≤K)
    (p:Link M.val)(hp:p∈actualRouteReads x (physicalPlaquetteRoute i j)):
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀u v o,∀e∈actualRouteReads
      ((G).site y u) ((G).pairPath y u v o),distFine(x,e.1)≤2*step.L+2*K+2) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀u o,∀e∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y u o),distFine(x,e.1)≤2*step.L+2*K+2) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀a:TagA,∀u:I,∀e∈actualRouteReads
      ((G).axialRoot y a) ((G).axialPath y a u),distFine(x,e.1)≤2*step.L+2*K+2) ∧
    (∀b:TagB,∀e∈actualRouteReads ((G).site p.1 ((G).sampleLeft p b))
      (List.replicate step.L (.inl p.2)),distFine(x,e.1)≤2*step.L+2*K+2) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀e:ActualOldRawPatchEdge432 T.lift,
      distFine(x,(G).site y ((G).edgeStart y e))≤2*step.L+2*K+2) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀f:ActualOldRawPatchFace432 T.lift,
      ∀e∈actualRouteReads ((G).face y f).1
        (physicalPlaquetteRoute ((G).face y f).2.1 ((G).face y f).2.2),
        distFine(x,e.1)≤2*step.L+2*K+2):=by
  have hNear:∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),
      distFine(x,fineCenter step.L step.hL hNM y)≤2*step.L:=by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    exact actualOldNativeFineCentersOfPlaquetteEndpoints432 step hNM x i j p hp y hy
  have hSite:∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀u:I,
      distFine(x,(G).site y u)≤2*step.L+K:=by
    intro y hy u
    have h0:=actualOldNativeWeakEndpointRadius432 (fineCenter step.L step.hL hNM y)
      (canonicalRoute (T.lift u))
    exact (actualOldNativeWeakSupTriangle432 (toNativeSite (fineCenter step.L step.hL hNM x))
      (toNativeSite (fineCenter step.L step.hL hNM y)) (toNativeSite ((G).site y u))).trans
      (add_le_add (hNear y hy) (h0.trans (hLift u)))
  have hRead:∀z:RawSite N.val,∀s:List Step,distFine(x,z)≤2*step.L+K→s.length≤K+2→
      ∀e∈actualRouteReads z s,distFine(x,e.1)≤2*step.L+2*K+2:=by
    intro z s hz hs e he
    have hr:=(actualOldNativeWeakReadRadius432 z s e he).trans hs
    exact (actualOldNativeWeakSupTriangle432 (toNativeSite (fineCenter step.L step.hL hNM x))
      (toNativeSite z) (toNativeSite e.1)).trans ((add_le_add hz hr).trans (by omega))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro y hy u v o e he
    exact hRead ((G).site y u) ((G).pairPath y u v o) (hSite y hy u)
      ((hPair u v o).trans (by omega)) e he
  · intro y hy u o e he
    exact hRead ((G).site y ((G).root y)) ((G).rootPath y u o)
      (hSite y hy ((G).root y)) ((hRoot u o).trans (by omega)) e he
  · intro y hy a u e he
    exact hRead ((G).axialRoot y a) ((G).axialPath y a u)
      (hSite y hy (axialDecode y a).1) ((hPair (axialDecode y a).1 u (axialDecode y a).2).trans (by omega)) e he
  · intro b e he
    exact hRead ((G).site p.1 ((G).sampleLeft p b)) (List.replicate step.L (.inl p.2))
      (hSite p.1 (by simp) _) (by simpa using (show step.L≤K+2 by omega)) e he
  · intro y hy e
    exact (hSite y hy ((G).edgeStart y e)).trans (by omega)
  · intro y hy f e he
    exact hRead ((G).face y f).1 (physicalPlaquetteRoute ((G).face y f).2.1 ((G).face y f).2.2)
      (hSite y hy f.val.1) (by simp [physicalPlaquetteRoute] <;> omega) e he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPlaquetteFineReadBall432
