import ActualOldNativeAllChannelFrozenProfile432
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
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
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

/-- Literal native form of old selected physical chart producer.
W is V, fit is at copied centeredReplica, selectors are geometric possible-link
active tests, frozen input is profiled UF times Ubar inverse on actual frozen
coordinates. No arbitrary A, independent Q, selector or frozen callbacks. -/
def actualOldNativeAllChannelCanonicalSelectedRows432:
    Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M):=
  actualOldNativeAllChannelSelectedAffineRows432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut sf sb af

local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

theorem actualOldNativeAllChannelCanonicalFineGated432(f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    (A).L (idH,.inl (f,0,c)) q=if sf idH f then Real.sqrt (1/384:ℝ)*Real.sqrt row.cdfine*
      actualNativeCurvatureJet Ubar f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c else 0:=by
  exact actualOldNativeAllChannelGatedFineIdentity432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut sf sb af f c q

theorem actualOldNativeAllChannelCanonicalNoiseGated432(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    (A).L (idH,.inr (e,c)) q=if sb idH e then (-Real.sqrt (1/384:ℝ)*Real.sqrt step.κ)*
      actualOldDirectReferenceDQValue432 N Ubar (D e) c q else 0:=by
  exact actualOldNativeAllChannelGatedNoiseIdentity432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut sf sb af e c q
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalFineGated432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalNoiseGated432
