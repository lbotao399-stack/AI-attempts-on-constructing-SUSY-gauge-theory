import ActualOldNativeCanonicalRatioOrderedPairs432
import ActualOldNativeRatioReadCoverConnected432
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
local instance b1CanonicalRatioGuardN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1CanonicalRatioGuardM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1CanonicalRatioGuardNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1CanonicalRatioGuardMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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

/-! Original ratio label deterministic legal-support guard. For a failed
physical pair guard the literal coefficient is exactly zero on EVERY
field with the same original geometry. On a legal guard the complete
ordered read-ball cover is connected along actual consecutive reads. -/ 
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r
local notation "d"=>actualOldNativeColumnDist432 N M step.L
variable {J:Type}

def actualOldNativeRatioLabelPotentialGuard432(dd:Col→Col→ℝ)(RE RA:ℝ)(loc:J↪Col):RatioLabel Col J→Prop
  | .linear _=>True
  | .quadratic i j x l=>actualOldNativeRatioOrderedPairOK432 dd RE RA (loc i) (loc j) (x::l)

theorem actualOldNativeCanonicalRatioPotentialGuardZero432(P:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(hr:0≤r)(β:ℂ)(g:ℝ)(loc:J↪Col)(q:RatioLabel Col J):
    let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
    ¬actualOldNativeRatioLabelPotentialGuard432 d (2*B+(r/10+2)) (2*B) loc q→
    ratioCoefficient (fullSelectedGram Win A) O (fullSelectedSource Win A) β g loc q=0:=by
  intro B h
  cases q with
  | linear i=>exact False.elim (h trivial)
  | quadratic i j x l=>
    have hz:actualRatioChain (fullSelectedGram Win A)
      (fullSelectedGram Win A*actualSymCovariance (fullSelectedGram Win A) O-1) (loc i) (loc j) (x::l)=0:=by
      by_contra hn
      exact h (actualOldNativeCanonicalRatioOrderedPairs432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen P hLift hr (loc i) (loc j) (x::l) hn).1
    simp [ratioCoefficient,hz]

theorem actualOldNativeRatioPotentialGuardConnected432(b:ℕ)(RE RA:ℝ)(hE:RE≤(b:ℝ))(hA:RA≤(b:ℝ))
    (loc:J↪Col)(q:RatioLabel Col J)(h:actualOldNativeRatioLabelPotentialGuard432 d RE RA loc q):
    (ratioFullReads loc q).IsChain (fun p q=>((actualOldNativeRatioReadSiteBall432 N M step.L p b)∩(actualOldNativeRatioReadSiteBall432 N M step.L q b)).Nonempty):=by
  cases q with
  | linear i=>exact List.isChain_singleton _
  | quadratic i j x l=>exact actualOldNativeRatioReadBallOrderedConnected432 N M step.L b RE RA hE hA (loc i) (loc j) (x::l) h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioPotentialGuardZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPotentialGuardConnected432
