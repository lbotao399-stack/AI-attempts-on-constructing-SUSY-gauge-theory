import ActualOldNativeCanonicalHeldFineNoiseLocalAffine432
import ActualOldNativeCanonicalHeldFineSecondaryLocalAffine432
import OriginalActualAnnularAffineReserve851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1HeldEnergyN31CanonicalHeldAnnularRemainder : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyM31CanonicalHeldAnnularRemainder : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetric31CanonicalHeldAnnularRemainder : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNE31CanonicalHeldAnnularRemainder : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1HeldEnergyAct31CanonicalHeldAnnularRemainder : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut



local notation "X0" h=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Ubar h



open XuGap.ActualAnnularAffineReserve851
local notation "X1" U h=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U h

local notation "sel" h b=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b


/-- Literal actual current, extracted from the original compiler equality,
with the dependent draw domain inferred exactly once. -/
noncomputable abbrev actualOldNativeCanonicalHeldCurrentPoint432 :=
  fun (g:ℝ) z (h:H) (b:IR) =>
  actualOldNativeHeldEqLeft432
    (@actualOldNativeCanonicalHeldAffineDefinition432 N M I inferInstance inferInstance inferInstance
      step hNM T V TagA TagB inferInstance inferInstance inferInstance inferInstance
      axialDecode member decode δF δQ Cn a β hδQ steps row v cut Seed sites r tag UF dchart cfrozen χfrozen g z h b)

/-- Division by the original strictly positive channel weight occurs once. -/
theorem actualOldNativeAnnularNormalizedRemainderCore432
    {a0 b0:ℝ}(s C:ℝ)(hEq:a0=Real.sqrt (1/384:ℝ)*b0)
    (hErr:|s-b0|≤C):|s-a0/Real.sqrt (1/384:ℝ)|≤C:=by
  rw [hEq,mul_div_cancel_left₀ _ (by positivity:Real.sqrt (1/384:ℝ)≠0)]
  exact hErr

noncomputable abbrev actualOldNativeCanonicalHeldFinePrimaryRemainder432 :=
  fun (g:ℝ) z (U:Config N.val) (h:H) (f:RegisteredFace N.val) (c:Fin 3)
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h (.inl (f,0,c))=true) (E:Finset (Link N.val))
    (hSupp:∀q:ActualOldOrdinaryNativeCol432 N,q.1 ∉ E → rawL (h,(.inl (f,0,c))) q=0) (C:ℝ) =>
  actualOldNativeAnnularNormalizedRemainderCore432 (trueFineResidual (actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut U h) f 0 c) C
    (actualOldNativeCanonicalHeldFinePrimaryLocalAffine432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z h f c hsel E hSupp)

noncomputable abbrev actualOldNativeCanonicalHeldFineSecondaryRemainder432 :=
  fun (g:ℝ) z (U:Config N.val) (h:H) (f:RegisteredFace N.val) (c:Fin 3)
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h (.inl (f,1,c))=true) (E:Finset (Link N.val))
    (hSupp:∀q:ActualOldOrdinaryNativeCol432 N,q.1 ∉ E → rawL (h,(.inl (f,1,c))) q=0) (C:ℝ) =>
  actualOldNativeAnnularNormalizedRemainderCore432 (trueFineResidual (actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut U h) f 1 c) C
    (actualOldNativeCanonicalHeldFineSecondaryLocalAffine432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z h f c hsel E hSupp)

noncomputable abbrev actualOldNativeCanonicalHeldNoiseRemainder432 :=
  fun (g:ℝ) z (U:Config N.val) (h:H) (e:RegisteredBond M.val) (c:Fin 3)
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h (.inr (e,c))=true) (E:Finset (Link N.val))
    (hSupp:∀q:ActualOldOrdinaryNativeCol432 N,q.1 ∉ E → rawL (h,(.inr (e,c))) q=0) (C:ℝ) =>
  actualOldNativeAnnularNormalizedRemainderCore432 (trueNoiseResidual (actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut U h) e c) C
    (actualOldNativeCanonicalHeldNoiseLocalAffine432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z h e c hsel E hSupp)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldFinePrimaryRemainder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldFineSecondaryRemainder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldNoiseRemainder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldCurrentPoint432
