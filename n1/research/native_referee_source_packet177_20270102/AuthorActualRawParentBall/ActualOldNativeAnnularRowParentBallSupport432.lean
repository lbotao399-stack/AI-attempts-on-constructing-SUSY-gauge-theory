import ActualOldNativeCanonicalHeldAffineLocalDirection432
import ActualOldNativeCanonicalRowSupportRadius432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1HeldEnergyNParentSupport : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyMParentSupport : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetricParentSupport : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNEParentSupport : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "AA"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local instance b1HeldEnergyActParentSupport : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
variable (g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites r tree→ℝ)


/-- Literal finite local read ball of physical fine links; chosen
before any numerical row value. All relevant contour and predictor
reads may be included by their genuine parent-radius receipts. -/
def actualOldNativeAnnularRowParentBall432(L:ℕ)(x:NativeSite M.val)(B:ℝ):Finset (Link N.val):=by
  classical
  exact Finset.univ.filter (fun e=>dist x (nativeCenteredParent (m:=M.val) L e.1)≤B)

include UF dchart cfrozen χfrozen
/-- Original selected affine raw column is structurally zero outside
the parent-radius ball. Uses the actual selected canonical row
potential theorem, not any observed zero. This is the hSupp needed
by the exact local held-affine current. -/
theorem actualOldNativeAnnularRowParentBallSupport432(h:H)(b:IR)(P:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b=true)
    (B:ℝ)(hB:actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P≤B)
    (q:ActualOldOrdinaryNativeCol432 N)
    (hq:q.1∉actualOldNativeAnnularRowParentBall432 (N:=N) step.L
      (actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)) B):
    rawL (h,b) q=0:=by
  have hh:B<dist (actualOldNativeAllChannelRowAnchor432 N M step.L (h,b))
      (actualOldNativePhysicalColumnAnchor432 N M step.L q):=by
    apply lt_of_not_ge
    intro hd
    apply hq
    unfold actualOldNativeAnnularRowParentBall432
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact hd
  have hd:=hB.trans_lt hh
  cases b with
  | inl fc =>
    rcases fc with ⟨f,i,c⟩
    have hn:q.1∉actualOldNativeAffinePhysicalFinePotential432 h cut f:=by
      intro hm
      exact (not_le_of_gt hd) (actualOldNativeCanonicalRowPotentialRadius432 (hNM:=hNM) T V cut P hLift (h,.inl (f,i,c)) q hm)
    exact actualOldNativeAllChannelRawFineOutside432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v V cut h f i c q hn
  | inr ec =>
    rcases ec with ⟨e,c⟩
    have hn:q.1∉actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h e:=by
      intro hm
      exact (not_le_of_gt hd) (actualOldNativeCanonicalRowPotentialRadius432 (hNM:=hNM) T V cut P hLift (h,.inr (e,c)) q hm)
    exact actualOldNativeAllChannelRawNoiseOutside432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v V cut h e c q hn

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRowParentBallSupport432
