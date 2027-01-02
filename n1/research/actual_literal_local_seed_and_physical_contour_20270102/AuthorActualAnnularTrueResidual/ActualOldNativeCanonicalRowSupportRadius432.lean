import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeCanonicalPhysicalRowOutsideCoherent432
import ActualOldNativeAllChannelDQCanonicalRadius432
import ActualOldNativeSelectedPhysicalFloorFromGatedIdentityRows432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativePhysicalRowReadSupport432
import ActualOldBareHistoryDefinitionCore432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Native literal formula of the original old copied-field all-channel
affine producer. Same old corrected history, same registeredOrdinaryInput,
same Ubar, one weight √(1/384), actual physical signed column pull, original
right-trivial DQ, original pulled offset and frozen coordinate fold.
The signed geometry per h is an explicit original registration input.
The exact old Paper source-coimport/reindex remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1CanonicalRowSupportRadiusN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1CanonicalRowSupportRadiusM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1CanonicalRowSupportRadiusNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1CanonicalRowSupportRadiusMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen

local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

/-- True actual original signed-row potential radius including the
full secondary ell canonical cut and original protected noise reads. -/
def actualOldNativeCanonicalRowSupportRadius432(P:ℕ):ℝ:=
  max (((cut+4:ℕ):ℝ)/(step.L:ℝ)+3) (((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2)
include hNM in
theorem actualOldNativeReachedFineAnchorDist432(h:H)(f u:RegisteredFace N.val)(i:Fin 2)(c:Fin 3)
    (hu:u∈actualOldNativeAffineReachedFineFaces432 cut f):
    dist (actualOldNativeAllChannelRowAnchor432 N M step.L (h,.inl (f,i,c)))
      (actualOldNativeAllChannelRowAnchor432 N M step.L (h,.inl (u,i,c)))≤
      (cut:ℝ)/(step.L:ℝ)+1:=by
  have hh : u=f ∨ ∃z:Fin 4→Fin (2*cut+1),(canonicalRoute (boundedLiftVector cut z)).length≤cut ∧
      endSigned f.1 (canonicalRoute (boundedLiftVector cut z))=u.1:=by
    simpa [actualOldNativeAffineReachedFineFaces432] using hu
  rcases hh with rfl|⟨z,hp,he⟩
  · simp <;> positivity
  · have hreach:actualOldNativeReach432 f.1 u.1 cut:=⟨canonicalRoute (boundedLiftVector cut z),hp,he⟩
    have hsup:=actualOldNativePhysicalReachSup432 f.1 u.1 cut hreach
    have hp:=actualOldNativeSignedParentMetric432 step.L step.hL hNM h f.1 u.1
    have hsupR:(nativeSupDist (toNativeSite f.1) (toNativeSite u.1):ℝ)≤cut:=by exact_mod_cast hsup
    exact hp.trans (add_le_add (div_le_div_of_nonneg_right hsupR (Nat.cast_nonneg step.L)) le_rfl)
theorem actualOldNativeCanonicalRowPotentialRadius432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (rr:ActualOldNativeAllChannelInputRow432 N M)(q:Col)
    (hmem:match rr.2 with
      | .inl (f,_,_)=>q.1∈actualOldNativeAffinePhysicalFinePotential432 rr.1 cut f
      | .inr (e,_)=>q.1∈actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V rr.1 e):
    dist (actualOldNativeAllChannelRowAnchor432 N M step.L rr)
      (actualOldNativePhysicalColumnAnchor432 N M step.L q)≤
      actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P:=by
  rcases rr with ⟨h,rr⟩
  cases rr with
  | inl fc=>
    rcases fc with ⟨f,i,c⟩
    dsimp only at hmem
    obtain ⟨e,he,heq⟩:=Finset.mem_image.mp hmem
    obtain ⟨u,hu,heu⟩:=Finset.mem_biUnion.mp he
    have hInv:actualOldNativeAffineSignedStoredInv432 h q.1=e:=by
      rw [←heq,actualOldNativeAffineSignedStoredInvLeft432]
    have h0:=actualOldNativeReachedFineAnchorDist432 (step:=step) (hNM:=hNM) cut h f u i c hu
    have h1:=actualOldNativeAllChannelDFSupportRadius432 step.L step.hL hNM h u i c q (by rw [hInv]; exact heu)
    refine (dist_triangle _ (actualOldNativeAllChannelRowAnchor432 N M step.L (h,.inl (u,i,c))) _).trans ?_
    refine (add_le_add h0 h1).trans ?_
    apply le_trans _ (le_max_left _ _)
    push_cast
    ring_nf <;> norm_num
  | inr ec=>
    rcases ec with ⟨e,c⟩
    dsimp only at hmem
    obtain ⟨l,hl,heq⟩:=Finset.mem_image.mp hmem
    have hInv:actualOldNativeAffineSignedStoredInv432 h q.1=l:=by
      rw [←heq,actualOldNativeAffineSignedStoredInvLeft432]
    have h1:=actualOldNativeAllChannelDQCanonicalRadius432 (hNM:=hNM) T V P hLift h e c q (by rw [hInv]; exact hl)
    exact h1.trans (le_max_right _ _)
theorem actualOldNativeCanonicalRowOutsideRadius432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (rr:ActualOldNativeAllChannelInputRow432 N M)(q:Col)
    (hd:actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P<
      dist (actualOldNativeAllChannelRowAnchor432 N M step.L rr)
      (actualOldNativePhysicalColumnAnchor432 N M step.L q)):
    (A).L rr q=0:=by
  have hn:¬(match rr.2 with
      | .inl (f,_,_)=>q.1∈actualOldNativeAffinePhysicalFinePotential432 rr.1 cut f
      | .inr (e,_)=>q.1∈actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V rr.1 e):=
    fun hm=>(not_le_of_gt hd) (actualOldNativeCanonicalRowPotentialRadius432 (hNM:=hNM) T V cut P hLift rr q hm)
  rcases rr with ⟨h,rr⟩
  cases rr with
  | inl fc=>
    rcases fc with ⟨f,i,c⟩
    exact actualOldNativeAllChannelSelectedFineOutside432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v V cut sf sb af h f i c q hn
  | inr ec=>
    rcases ec with ⟨e,c⟩
    exact actualOldNativeAllChannelSelectedNoiseOutside432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v V cut sf sb af h e c q hn
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRowPotentialRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRowOutsideRadius432
