import ActualOldNativeRawPlaquetteFineReadBall432
import ActualOldNativeWeakCoarseBallFrame432

/-! Same one proof-only fine rectangle comparison gauge over
ALL true raw predictor bond reads of an original coarse physical
plaquette. The actual local fine plaquette chord bound gives the
complete weak numerical read predicates, not a numerical Q bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01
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
theorem actualOldNativeRawPlaquetteFineComparisonWeak432
    (x:RawSite M.val)(i j:Fin 4)(K:ℕ)(hL2:2≤step.L)(hLK:step.L≤K)
    (hLift:∀u:I,(canonicalRoute (T.lift u)).length≤K)
    (hPair:∀u v o,(actualOrderedLiftRoute o (T.lift v-T.lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o (T.lift u)).length≤K)
    (U:Config N.val)(A:ℝ)(hA:0≤A)
    (hP:2*(2*step.L+2*K+2)+2<N.val)
    (hPlaquette:∀z:RawSite N.val,
      nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM x)) (toNativeSite z)≤2*step.L+2*K+4→
      ∀a b:Fin 4,chord (plaquetteGroup U z a b)≤A)
    (p:Link M.val)(hp:p∈actualRouteReads x (physicalPlaquetteRoute i j)):
    let D:=2*step.L+2*K+2
    let z:=fineCenter step.L step.hL hNM x
    let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 z D) U
    let U1:=actualOldLocalGaugeField432 g U
    let d:=6*A*(2*(D:ℝ)+2)
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀u v o,∀e∈actualRouteReads
      ((G).site y u) ((G).pairPath y u v o),chord (U1 e)≤d) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀u o,∀e∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y u o),chord (U1 e)≤d) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀a:TagA,∀u:I,∀e∈actualRouteReads
      ((G).axialRoot y a) ((G).axialPath y a u),chord (U1 e)≤d) ∧
    (∀b:TagB,∀e∈actualRouteReads ((G).site p.1 ((G).sampleLeft p b))
      (List.replicate step.L (.inl p.2)),chord (U1 e)≤d) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀e:ActualOldRawPatchEdge432 T.lift,
      chord (U1 ((G).site y ((G).edgeStart y e),(G).edgeAxis y e))≤d) ∧
    (∀y∈({p.1,advance p.1 p.2}:Finset (RawSite M.val)),∀f:ActualOldRawPatchFace432 T.lift,
      ∀e∈actualRouteReads ((G).face y f).1
        (physicalPlaquetteRoute ((G).face y f).2.1 ((G).face y f).2.2),
        chord (U1 e)≤d):=by
  intro D z g U1 d
  have hBall:∀e:Link N.val,nativeSupDist (toNativeSite z) (toNativeSite e.1)≤D→chord (U1 e)≤d:=by
    have h:=actualOldNativeWeakCoarseBallFrame432 z D hP U A hA
      (fun y hy=>hPlaquette y (by dsimp [D,z] at hy;omega))
    simpa [g,U1,d,Nat.cast_add,Nat.cast_mul] using h
  obtain ⟨hpairs,hroots,haxial,hline,hedge,hface⟩:=
    actualOldNativeRawPlaquetteFineReadBall432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      x i j K hL2 hLK hLift hPair hRoot p hp
  exact ⟨
    (fun y hy u v o e he=>hBall e (hpairs y hy u v o e he)),
    (fun y hy u o e he=>hBall e (hroots y hy u o e he)),
    (fun y hy a u e he=>hBall e (haxial y hy a u e he)),
    (fun b e he=>hBall e (hline b e he)),
    (fun y hy e=>hBall _ (hedge y hy e)),
    (fun y hy f e he=>hBall e (hface y hy f e he))⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPlaquetteFineComparisonWeak432
