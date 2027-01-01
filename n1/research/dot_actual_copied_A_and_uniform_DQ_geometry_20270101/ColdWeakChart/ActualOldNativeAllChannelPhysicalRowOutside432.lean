import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeSignedAffineCoordinateInverse432

/-! Exact physical support of all native copied signed channels.
Fine/ell rows supported on all cut-reachable fine face routes; protected
noise supported on complete two-endpoint and connector read roster.
No pruning by numeric value, no pointwise approximate bound. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us"=>fun h=>actualOldNativeAffineSignedField432 Ubar h

theorem actualOldNativeAffineEllOutside432(F:FlatSymbol HistTwo HistTwo)(U:Config N.val)
    (cut:ℕ)(f g:RegisteredFace N.val)(a b:Fin 3)
    (hg:g∉actualOldNativeAffineReachedFineFaces432 cut f):
    actualCanonicalGaugeCoefficient F U cut f.1 g.1 f.2 g.2 a b=0:=by
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro z _
  dsimp only
  have hn:¬((canonicalRoute (boundedLiftVector cut z)).length≤cut ∧
      endSigned f.1 (canonicalRoute (boundedLiftVector cut z))=g.1):=by
    intro h
    apply hg
    simp only [actualOldNativeAffineReachedFineFaces432,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Or.inr ⟨z,h⟩
  simp [hn]

theorem actualOldNativeAllChannelPhysicalDFOutside432(h:H)(f:RegisteredFace N.val)(c:Fin 3)
    (q:ActualOldDirectCol432 N)
    (hq:q.1∉(actualOldOrdinaryFacePotential432 f).image (actualOldNativeAffineSignedStored432 h)):
    actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q=0:=by
  unfold actualOldNativeAllChannelPhysicalDF432
  apply actualOldNativeAffinePhysicalColumnOutside432 _ _ (actualOldOrdinaryFacePotential432 f) _ _ q
  · exact hq
  · intro e d he
    exact actualOldNativeFinePhysicalReadOutside432 N (Us h) f (e,d) c he

theorem actualOldNativeAllChannelPhysicalDQOutside432(h:H)(e:Link M.val)(c:Fin 3)
    (q:ActualOldDirectCol432 N)
    (hq:q.1∉actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h e):
    actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q=0:=by
  let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
  unfold actualOldNativeAllChannelPhysicalDQ432
  apply actualOldNativeAffinePhysicalColumnOutside432 _ _
    (actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis) _ _ q
  · exact hq
  · intro l d hl
    exact actualOldDirectDQCompleteReadOutside432 N (Us h) D (l,d) c hl

variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)(member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
  (W:Config M.val)(cut:ℕ)
local notation "Lraw"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut
local notation "X" h=>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut h

theorem actualOldNativeAllChannelRawFineOutside432(h:H)(f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3)
    (q:ActualOldDirectCol432 N)
    (hq:q.1∉actualOldNativeAffinePhysicalFinePotential432 h cut f):
    Lraw (h,.inl (f,i,c)) q=0:=by
  classical
  have hlocal:∀g∈actualOldNativeAffineReachedFineFaces432 cut f,
      q.1∉(actualOldOrdinaryFacePotential432 g).image (actualOldNativeAffineSignedStored432 h):=by
    intro g hg he
    obtain ⟨e,he,heq⟩:=Finset.mem_image.mp he
    apply hq
    exact Finset.mem_image.mpr ⟨e,Finset.mem_biUnion.mpr ⟨g,hg,he⟩,heq⟩
  unfold actualOldNativeAllChannelRawL432
  by_cases hi:i=0
  · simp [hi,actualOldNativeAllChannelPhysicalDFOutside432 (step:=step) V h f c q
      (hlocal f (by simp [actualOldNativeAffineReachedFineFaces432]))]
  · simp only [hi,if_false]
    suffices hsum:(∑u:RegisteredFace N.val×Fin 3,(X h).ell (f,c) u*
        actualOldNativeAllChannelPhysicalDF432 (step:=step) V h u.1 u.2 q)=0 by rw [hsum,mul_zero]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu:u.1∈actualOldNativeAffineReachedFineFaces432 cut f
    · rw [actualOldNativeAllChannelPhysicalDFOutside432 (step:=step) V h u.1 u.2 q (hlocal _ hu),mul_zero]
    · have hz:=actualOldNativeAffineEllOutside432
        (restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
        (Us h) cut f u.1 c u.2 hu
      change (actualCanonicalGaugeCoefficient _ (Us h) cut f.1 u.1.1 f.2 u.1.2 c u.2)*_=_
      rw [hz,zero_mul]

theorem actualOldNativeAllChannelRawNoiseOutside432(h:H)(e:Link M.val)(c:Fin 3)
    (q:ActualOldDirectCol432 N)
    (hq:q.1∉actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h e):
    Lraw (h,.inr (e,c)) q=0:=by
  simp [actualOldNativeAllChannelRawL432,
    actualOldNativeAllChannelPhysicalDQOutside432 (hNM:=hNM) T V h e c q hq]

variable (sf:H→RegisteredFace N.val→Bool)(sb:H→RegisteredBond M.val→Bool)
  (frozenVec:ActualOldDirectCol432 N→ℝ)
local notation "A"=>actualOldNativeAllChannelSelectedAffineRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut sf sb frozenVec

theorem actualOldNativeAllChannelSelectedFineOutside432(h:H)(f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3)
    (q:ActualOldDirectCol432 N)(hq:q.1∉actualOldNativeAffinePhysicalFinePotential432 h cut f):
    (A).L (h,.inl (f,i,c)) q=0:=by
  simp [actualOldNativeAllChannelSelectedAffineRows432,
    actualOldNativeAllChannelRawFineOutside432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a b hδQ steps row v W cut h f i c q hq]

theorem actualOldNativeAllChannelSelectedNoiseOutside432(h:H)(e:Link M.val)(c:Fin 3)
    (q:ActualOldDirectCol432 N)(hq:q.1∉actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h e):
    (A).L (h,.inr (e,c)) q=0:=by
  simp [actualOldNativeAllChannelSelectedAffineRows432,
    actualOldNativeAllChannelRawNoiseOutside432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a b hδQ steps row v W cut h e c q hq]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRawFineOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRawNoiseOutside432

#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelSelectedFineOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelSelectedNoiseOutside432
