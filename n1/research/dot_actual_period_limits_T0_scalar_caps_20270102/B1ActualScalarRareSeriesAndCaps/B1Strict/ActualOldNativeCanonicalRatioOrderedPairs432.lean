import ActualOldNativeCanonicalRatioPhysicalSupports432
import ActualOldNativeRatioOrderedNonzeroGeometry432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1CanonicalRatioPairN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1CanonicalRatioPairM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1CanonicalRatioPairNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1CanonicalRatioPairMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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

/-- Every nonzero actual original ratio chain uses only consecutive physical
pairs inside the actual Gram and defect radii. Not an evaluated-support premise:
the canonical physical sparse theorem holds for every same geometry AA. -/
theorem actualOldNativeCanonicalRatioOrderedPairs432(P:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(hr:0≤r)
    (i j:Col)(l:List Col):
    let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
    let GG:=fullSelectedGram Win A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
    let d:=actualOldNativeColumnDist432 N M step.L
    let E:=GG*actualSymCovariance GG O-1
    actualRatioChain GG E i j l≠0→
      actualOldNativeRatioOrderedPairOK432 d (2*B+(r/10+2)) (2*B) i j l∧
      d i j≤(l.length:ℝ)*(2*B+(r/10+2))+2*B:=by
  intro B GG O d E hn
  have hs:=actualOldNativeCanonicalRatioPhysicalSupports432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen P hLift hr
  dsimp only at hs
  have hp:=actualOldNativeRatioNonzeroOrderedPairs432 GG E d (2*B+(r/10+2)) (2*B)
      hs.2.1 hs.2.2.2 i j l hn
  refine ⟨hp,actualOldNativeRatioOrderedEndpointRadius432 d _ _ ?_ i j l hp⟩
  intro x y z
  exact dist_triangle _ _ _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioOrderedPairs432
