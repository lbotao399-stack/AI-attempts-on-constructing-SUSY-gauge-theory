import ActualOldNativeCenteredForestCoordinateCore432
import ActualOldNativeCopyWeakFromCoarseBall432
import ActualOldNativeRawGaugeGeometry432
import ActualOldNativeRawPairReverse432
import ActualOldNativeRawPlaquetteFineReadBall432
import ActualOldNativeRawTransformedQChord432
import ActualOldNativeSinePathQuadraticCore432
import ActualOldNativeWeakCoarseBallFrame432
import ActualOrderedLiftRouteCore432

/-! Complete actual original tree-slice relative-copy estimate (10.6). -/

/-! ActualOldNativeTrueCenteredTreeRoute432 -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeRawLocalTreeRoute432(L:ℕ)(tag:Site m→FrameOrder)(x:Site n):List Step:=
  actualOrderedLiftRoute (tag (physicalParent L x)) (actualOldNativeCenteredOffset432 L x)

theorem actualOldNativeRawLocalTreeRouteEnd432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(x:Site n):
    endSigned (actualOldNativeCenteredRoot432 L hL hn x) (actualOldNativeRawLocalTreeRoute432 L tag x)=x:=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 (endSigned _ _) j=actualOldNativeCoord432 x j
  rw [actualOldNativeCoordEndSigned432,actualOldNativeRawLocalTreeRoute432,actualOrderedLiftNet]
  exact actualOldNativeRootOffset432 L hL hn x j

theorem actualOldNativeRawLocalOffsetBound432(L:ℕ)(hL:0<L)(x:Site n)(j:Fin 4):
    (actualOldNativeCenteredOffset432 L x j).natAbs≤L-1:=by
  unfold actualOldNativeCenteredOffset432
  have h:=Nat.mod_lt ((coord x j).val+(L-1)/2) hL
  omega

theorem actualOldNativeRawLocalTreeRouteLen432
    (L:ℕ)(hL:0<L)(tag:Site m→FrameOrder)(x:Site n):
    (actualOldNativeRawLocalTreeRoute432 L tag x).length≤4*(L-1):=by
  unfold actualOldNativeRawLocalTreeRoute432 actualOrderedLiftRoute
  simp only [List.length_append]
  have h(j:Fin 4):
      (axisRoute j (actualOldNativeCenteredOffset432 L x j)).length≤L-1:=by
    unfold axisRoute
    split <;> simp [actualOldNativeRawLocalOffsetBound432 L hL x j]
  have h0:=h (tag (physicalParent L x) 0)
  have h1:=h (tag (physicalParent L x) 1)
  have h2:=h (tag (physicalParent L x) 2)
  have h3:=h (tag (physicalParent L x) 3)
  omega

theorem actualOldNativeRawLocalRootFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):
    actualOldNativeCenteredRoot432 L hL hn (fineCenter L hL hn y)=fineCenter L hL hn y:=by
  unfold actualOldNativeCenteredRoot432
  rw [fineCenterParent]

theorem actualOldNativeRawLocalRouteAtFineCenter432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(tag:Site m→FrameOrder)(y:Site m):
    actualOldNativeRawLocalTreeRoute432 L tag (fineCenter L hL hn y)=[]:=by
  have hc:(L-1)/2<L:=by omega
  have hz:actualOldNativeCenteredOffset432 L (fineCenter L hL hn y)=(fun _=>0):=by
    funext j
    unfold actualOldNativeCenteredOffset432
    rw [fineCenterCoord]
    simp [Nat.mod_eq_of_lt hc]
  simp [actualOldNativeRawLocalTreeRoute432,hz,actualOrderedLiftRoute,axisRoute]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeRouteEnd432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeRouteLen432

/-! ActualOldNativeTreeRawLinkRoute432 -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeQuaternionChord851
open scoped BigOperators
theorem actualOldNativeTreeReadOne432{n:ℕ}[NeZero n](U:Config n)(x:Site n)(p:List Step)
    (h:∀e∈actualRouteReads x p,U e=1):signedTransport U x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hh:stepUnit U x s=1:=by
      cases s with
      | inl i=>exact h (x,i) (by simp [actualRouteReads,stepStoredLink])
      | inr i=>simp [stepUnit,h (retreat x i,i) (by simp [actualRouteReads,stepStoredLink])]
    rw [signedTransport,hh,ih (stepEnd x s) (fun e he=>h e (by simp [actualRouteReads,he])),mul_one]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
def actualOldNativeTreeLinkRoute432(e:Link N.val):List Step:=
  actualOldNativeRawLocalTreeRoute432 L tag e.1++[.inl e.2]++
    reverseGaugeRoute (actualOldNativeRawLocalTreeRoute432 L tag (advance e.1 e.2))
theorem actualOldNativeTreeLinkRouteEnd432(e:Link N.val):
    endSigned (actualOldNativeCenteredRoot432 L hL hNM e.1) (actualOldNativeTreeLinkRoute432 L tag e)=
      actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2):=by
  unfold actualOldNativeTreeLinkRoute432
  rw [endSigned_append,endSigned_append,actualOldNativeRawLocalTreeRouteEnd432]
  simp only [endSigned,stepEnd]
  conv_lhs =>
    arg 1
    rw [←actualOldNativeRawLocalTreeRouteEnd432 L hL hNM tag (advance e.1 e.2)]
  exact actualGaugeReverseEnd _ _
theorem actualOldNativeTreeLinkRouteTransport432(U:Config N.val)(e:Link N.val)
    (hTree:∀x:Site N.val,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 L tag x),U f=1):
    signedTransport U (actualOldNativeCenteredRoot432 L hL hNM e.1) (actualOldNativeTreeLinkRoute432 L tag e)=U e:=by
  unfold actualOldNativeTreeLinkRoute432
  rw [signedTransport_append,signedTransport_append,actualOldNativeRawLocalTreeRouteEnd432]
  simp only [signedTransport,stepUnit,stepEnd,mul_one,endSigned]
  rw [endSigned_append,actualOldNativeRawLocalTreeRouteEnd432]
  change _ * _ * signedTransport U (advance e.1 e.2) _ = _
  conv_lhs =>
    arg 2
    arg 2
    rw [←actualOldNativeRawLocalTreeRouteEnd432 L hL hNM tag (advance e.1 e.2)]
  rw [actualOldNativeSignedReverseTransport432,
    actualOldNativeTreeReadOne432 U _ _ (hTree e.1),actualOldNativeTreeReadOne432 U _ _ (hTree (advance e.1 e.2))]
  simp
theorem actualOldNativeTreeLinkRouteLength432(e:Link N.val)(hL:0<L):
    (actualOldNativeTreeLinkRoute432 L tag e).length≤8*L+1:=by
  have h0:=actualOldNativeRawLocalTreeRouteLen432 L hL tag e.1
  have h1:=actualOldNativeRawLocalTreeRouteLen432 L hL tag (advance e.1 e.2)
  have hrev:∀p:List Step,(reverseGaugeRoute p).length=p.length:=by
    intro p; induction p with
    | nil=>rfl
    | cons s p ih=>simp [reverseGaugeRoute,ih]
  unfold actualOldNativeTreeLinkRoute432
  simp only [List.length_append,List.length_singleton,hrev]
  omega
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeLinkRouteTransport432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeLinkRouteLength432

/-! ActualOldNativeTreeCopyRelative432 -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeQuaternionChord851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeTreeGaugeRouteChord432 (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (U:Config N.val)
    (hTree:∀x:Site N.val,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 L tag x),U f=1)
    (e:Link N.val)(g:Site N.val→SU2)(δ:ℝ)(hδ:0≤δ)
    (hPath:∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
      (actualOldNativeTreeLinkRoute432 L tag e),chord (actualOldLocalGaugeField432 g U f)≤δ):
    chord (g (actualOldNativeCenteredRoot432 L hL hNM e.1)*U e*(g (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))⁻¹)≤(8*(L:ℝ)+1)*δ:=by
  have hc:=actualOldLocalWeakRouteChord432 (actualOldLocalGaugeField432 g U) (actualOldNativeCenteredRoot432 L hL hNM e.1) (actualOldNativeTreeLinkRoute432 L tag e) δ hδ hPath
  rw [actualOldLocalGaugeTransport432,actualOldNativeTreeLinkRouteEnd432,
    actualOldNativeTreeLinkRouteTransport432 L hL hNM tag U e hTree] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldNativeTreeLinkRouteLength432 L tag e hL) hδ)

theorem actualOldNativeTreeInternalCopyRelative432 (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (U:Config N.val)(W:Config M.val)
    (hTree:∀x:Site N.val,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 L tag x),U f=1)
    (e:Link N.val)(g:Site N.val→SU2)(δ:ℝ)(hδ:0≤δ)
    (hPath:∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
      (actualOldNativeTreeLinkRoute432 L tag e),chord (actualOldLocalGaugeField432 g U f)≤δ)
    (hInternal:¬crosses L e.1 e.2):
    chord (U e*(centeredReplica L W e)⁻¹)≤(8*(L:ℝ)+1)*δ:=by
  have he:(actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))=(actualOldNativeCenteredRoot432 L hL hNM e.1):=by
    unfold actualOldNativeCenteredRoot432
    rw [actualOldNativeCopyPhysicalParentAdvance432 L hNM,if_neg hInternal]
  have hc:=actualOldNativeTreeGaugeRouteChord432 L hL hNM tag U hTree e g δ hδ hPath
  rw [he,chordConj] at hc
  simpa [centeredReplica,hInternal] using hc

/-- For a true crossing, same raw tag Q at its actual coarse parent.
The auxiliary box gauge is used only for local field comparison;
its endpoints are the true centers and the physical (actualOldNativeTreeLinkRoute432 L tag e) includes the actual link. -/
theorem actualOldNativeTreeCrossingCopyRelative432 (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (U:Config N.val)(W:Config M.val)
    (hTree:∀x:Site N.val,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 L tag x),U f=1)
    (e:Link N.val)(g:Site N.val→SU2)(δ:ℝ)(hδ:0≤δ)
    (hPath:∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
      (actualOldNativeTreeLinkRoute432 L tag e),chord (actualOldLocalGaugeField432 g U f)≤δ)
    (hCross:crosses L e.1 e.2)
    (Q Qg:Config M.val)(A:ℝ)(hQWeak:chord (Qg (physicalParent L e.1,e.2))≤A)
    (hQGauge:Qg (physicalParent L e.1,e.2)=g (actualOldNativeCenteredRoot432 L hL hNM e.1)*Q (physicalParent L e.1,e.2)*(g (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))⁻¹):
    chord (U e*(centeredReplica L W e)⁻¹)≤
      (8*(L:ℝ)+1)*δ+A+chord (W (physicalParent L e.1,e.2)*(Q (physicalParent L e.1,e.2))⁻¹):=by
  let q:Link M.val:=(physicalParent L e.1,e.2)
  have hc:=actualOldNativeTreeGaugeRouteChord432 L hL hNM tag U hTree e g δ hδ hPath
  have he:chord (U e*(Q q)⁻¹)=chord ((g (actualOldNativeCenteredRoot432 L hL hNM e.1)*U e*(g (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))⁻¹)*(Qg q)⁻¹):=by
    rw [show Qg q=g (actualOldNativeCenteredRoot432 L hL hNM e.1)*Q q*(g (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))⁻¹ from hQGauge]
    rw [show (g (actualOldNativeCenteredRoot432 L hL hNM e.1)*U e*(g (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))⁻¹)*(g (actualOldNativeCenteredRoot432 L hL hNM e.1)*Q q*(g (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))⁻¹)⁻¹=
      g (actualOldNativeCenteredRoot432 L hL hNM e.1)*(U e*(Q q)⁻¹)*(g (actualOldNativeCenteredRoot432 L hL hNM e.1))⁻¹ by group,chordConj]
  have hDiff:chord (U e*(Q q)⁻¹)≤(8*(L:ℝ)+1)*δ+A:=by
    rw [he]
    have hh:=nativeChordMul (g (actualOldNativeCenteredRoot432 L hL hNM e.1)*U e*(g (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))⁻¹) (Qg q)⁻¹
    rw [chordInv] at hh
    exact hh.trans (add_le_add hc hQWeak)
  have ht:=nativeChordMul (U e*(Q q)⁻¹) (Q q*(W q)⁻¹)
  rw [show (U e*(Q q)⁻¹)*(Q q*(W q)⁻¹)=U e*(W q)⁻¹ by group,
    ←chordInv (Q q*(W q)⁻¹),mul_inv_rev,inv_inv] at ht
  rw [show centeredReplica L W e=W q by simp [centeredReplica,hCross,q]]
  exact ht.trans (add_le_add_left hDiff _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeInternalCopyRelative432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeCrossingCopyRelative432

/-! ActualOldNativeTreeRelativeFromOriginalRawQ432 -/
/-! One actual raw stored edge of the literal original tree slice.
The same auxiliary fine comparison gauge handles the true tree
route and (when crossing) the original Q, without reevaluating it. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(W:Config M.val)(tag:Site M.val→FrameOrder)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Q" => rawPredictor432 G U a b hδQ
variable (e:Link N.val)(g:Site N.val→SU2)(K:ℕ)(δ tnoise:ℝ)
local notation "Ug"=>actualOldLocalGaugeField432 g U
local notation "q" => (physicalParent (m:=M.val) step.L (Prod.fst e),Prod.snd e)
theorem actualOldNativeTreeRelativeFromOriginalRawQ432
    (hδ:0≤δ)(ht:0≤tnoise)(hsmall:3*(K:ℝ)*δ<1)(hpass:3*(K:ℝ)*δ<δF)(hL:step.L≤K)
    (hTree:∀x:Site N.val,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x),U f=1)
    (hΓ:∀f∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hNM e.1)
      (actualOldNativeTreeLinkRoute432 step.L tag e),chord (Ug f)≤δ)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hPRead:crosses step.L e.1 e.2→∀y∈({(q).1,advance (q).1 (q).2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),chord (Ug f)≤δ)
    (hRRead:crosses step.L e.1 e.2→∀y∈({(q).1,advance (q).1 (q).2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),chord (Ug f)≤δ)
    (hSRead:crosses step.L e.1 e.2→∀j:TagB,∀f∈actualRouteReads ((G).site (q).1 ((G).sampleLeft q j))
      (List.replicate step.L (.inl (q).2)),chord (Ug f)≤δ)
    (hNoise:crosses step.L e.1 e.2→chord (W q*(Q q)⁻¹)≤tnoise):
    chord (U e*(centeredReplica step.L W e)⁻¹)≤(8*(step.L:ℝ)+1)*δ+50*(K:ℝ)*δ+tnoise:=by
  by_cases hCross:crosses step.L e.1 e.2
  · let Qg:Config M.val:=fun p=>g (fineCenter step.L step.hL hNM p.1)*Q p*
      (g (fineCenter step.L step.hL hNM (advance p.1 p.2)))⁻¹
    have hQWeak:chord (Qg q)≤50*(K:ℝ)*δ:=
      actualOldNativeOriginalRawTransformedQChord432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
        g U a b hδQ q K δ hδ hsmall hpass hL hPLen hRLen (hPRead hCross) (hRRead hCross) (hSRead hCross)
    have hQGauge:Qg q=g (actualOldNativeCenteredRoot432 step.L step.hL hNM e.1)*Q q*
      (g (actualOldNativeCenteredRoot432 step.L step.hL hNM (advance e.1 e.2)))⁻¹:=by
      unfold Qg actualOldNativeCenteredRoot432
      rw [actualOldNativeCopyPhysicalParentAdvance432 step.L hNM,if_pos hCross]
    have hh:=actualOldNativeTreeCrossingCopyRelative432 step.L step.hL hNM tag U W hTree e g δ hδ hΓ
      hCross Q Qg (50*(K:ℝ)*δ) hQWeak hQGauge
    exact hh.trans (add_le_add_right (hNoise hCross) _)
  · have hh:=actualOldNativeTreeInternalCopyRelative432 step.L step.hL hNM tag U W hTree e g δ hδ hΓ hCross
    exact hh.trans (by linarith [mul_nonneg (show 0≤50*(K:ℝ) by positivity) hδ])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeRelativeFromOriginalRawQ432

/-! ActualOldNativeTreeRelativeFromFinePlaquettes432 -/
/-! Original raw relative-copy estimate on one actual stored edge
from genuine local fine plaquettes and original crossing noise,
using one common auxiliary raw gauge and the exact same original Q. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(W:Config M.val)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
local notation "Q" => rawPredictor432 G U a b hδQ
variable (e:Link N.val)(K:ℕ)(tFine tNoise:ℝ)
local notation "y" => physicalParent (m:=M.val) step.L (Prod.fst e)
local notation "q" => (y,Prod.snd e)
local notation "r0" => fineCenter step.L step.hL hNM y
local notation "D" => 2*step.L+2*K+2
local notation "δ" => 6*tFine*(2*((D:ℕ):ℝ)+2)
theorem actualOldNativeTreeRelativeFromFinePlaquettes432
    (hF:0≤tFine)(ht:0≤tNoise)(hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*D+2<N.val)
    (hsmall:3*(K:ℝ)*δ<1)(hpass:3*(K:ℝ)*δ<δF)
    (hTree:∀x:XuGap.ActualFiniteSU2OverlapU01.Site N.val,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x),U f=1)
    (hPlaquette:∀x:XuGap.ActualFiniteSU2OverlapU01.Site N.val,nativeSupDist (toNativeSite r0) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,chord (plaquetteGroup U x i j)≤tFine)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hNoise:crosses step.L e.1 e.2→chord (W q*(Q q)⁻¹)≤tNoise):
    chord (U e*(centeredReplica step.L W e)⁻¹)≤(8*(step.L:ℝ)+1)*δ+50*(K:ℝ)*δ+tNoise:=by
  let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 r0 D) U
  have hRead:∀f:Link N.val,nativeSupDist (toNativeSite r0) (toNativeSite f.1)≤D→
      chord (actualOldLocalGaugeField432 g U f)≤δ:=
    actualOldNativeWeakCoarseBallFrame432 r0 D hPeriod U tFine hF hPlaquette
  have hL:step.L≤K:=by omega
  have hp:(q)∈actualRouteReads y (physicalPlaquetteRoute e.2 e.2):=by
    rw [actualOldNativePhysicalPlaquetteStoredReads432]
    simp
  have hR:=actualOldNativeRawPlaquetteFineReadBall432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    y e.2 e.2 K hL2 hL hLift hPLen hRLen q hp
  have hΓ:∀f∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hNM e.1)
      (actualOldNativeTreeLinkRoute432 step.L tag e),chord (actualOldLocalGaugeField432 g U f)≤δ:=by
    intro f hf
    apply hRead
    exact (actualOldNativeWeakReadRadius432 _ _ f hf).trans
      ((actualOldNativeTreeLinkRouteLength432 step.L tag e step.hL).trans (by omega))
  exact actualOldNativeTreeRelativeFromOriginalRawQ432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδQ
    U W tag a b e g K δ tNoise (by positivity) ht hsmall hpass hL hTree hΓ hPLen hRLen
    (fun _ yy hy i j o f hf=>hRead f (hR.1 yy hy i j o f hf))
    (fun _ yy hy i o f hf=>hRead f (hR.2.1 yy hy i o f hf))
    (fun _ j f hf=>hRead f (hR.2.2.2.1 j f hf)) hNoise
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeTreeRelativeFromFinePlaquettes432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeRawLocalTreeMask432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (tag:Site m→FrameOrder)(e:Link n):Bool:=by
 classical exact decide (∃x:Site n,e∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hn x)
  (actualOldNativeRawLocalTreeRoute432 L tag x))
theorem actualOldNativeRawLocalTreeMaskReadsOne432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (tag:Site m→FrameOrder)(U:Config n)
    (hMask:∀f,actualOldNativeRawLocalTreeMask432 L hL hn tag f=true→U f=1):
    ∀x:Site n,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hn x)
      (actualOldNativeRawLocalTreeRoute432 L tag x),U f=1:=by
  intro x f hf
  apply hMask
  classical
  simp only [actualOldNativeRawLocalTreeMask432,decide_eq_true_eq]
  exact ⟨x,hf⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeMaskReadsOne432
