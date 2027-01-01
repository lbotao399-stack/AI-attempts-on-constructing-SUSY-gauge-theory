import B7ActualOldRatioTargetBudgetMassDomination432
import ActualOldRatioProjectedRootRegistry432
import B7ActualOldAffinePrimitiveTrueProjectedContainment432
import B7ActualOldRatioFactorStructuralMaskProjectedRadius432
import B7ActualOldLinearRatioStructuralMaskProjectedRadius432

/-! Actual current selected physical ratio target cover weight
uses exact same allocated linear and ordered factor read union.
No independent arbitrary label weight or physical root choice.
Remaining true extra metadata and same target support reentry
are explicit. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{I Seed Γ:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
  [Fintype Γ][DecidableEq Γ]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (cutC:Paper.Lattice M)(tc rsel:ℝ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local notation "parent" q=>nativeCenteredParent (m:=M.val) step.L q.1.1
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "Bd"=>actualOldAffinePotentialDiameterBound432 (step:=step) R
local notation "rad"=>actualOldOrdinaryWindowRadius432 step.L r
local notation "DG"=>((Bd+1)/2)/step.L+1
local notation "DE"=>((Bd+rad+1)/2)/step.L+1
local notation "C0"=>((rad+1)/2)/step.L+1
local notation "pad"=>actualOldAffineProjectedNativePadded432 T cutC R sites r tree tc rsel
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),|(T.sites h).lift x i|≤(P:ℤ))
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Rows0"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC R
  sites r tree UF dchart cfrozen χfrozen
local notation "w"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "G"=>fullSelectedGram w Rows0
local notation "src"=>fullSelectedSource w Rows0
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r
local notation "E"=>G*actualSymCovariance G O-1
-- Actual factor extra metadata has literal pair of physical columns.
variable (eE eG:Col→Col→Finset (NativeSite M.val))(eL:Act→Finset (NativeSite M.val))
local notation "readE"=>actualOldRatioCompleteDefectFactorProjectedRead432 T R sites r tree cutC tc rsel eE
local notation "readG"=>actualOldRatioCompleteGramFactorProjectedRead432 T R sites r tree cutC tc rsel eG
local notation "readL" i=>actualOldAffineProjectedPacket432 T
  (actualOldLinearRatioAffineSource432 T cutC R sites r tree tc rsel (w.loc i))∪eL i
local notation "labelRead"=>actualOldRatioProjectedLabelRead432 T R sites r tree cutC tc rsel eE eG eL
variable (p:YM.RG.BudgetPoint)

def actualOldRatioPhysicalTargetCoverWeight432(lab:Γ↪RatioLabel Col Act)(γ:Γ):ℝ:=
  p.mass (labelRead (lab γ)) 1

theorem actualOldRatioPhysicalTargetCoverWeightGeOne432(lab:Γ↪RatioLabel Col Act)(γ:Γ):
    1≤actualOldRatioPhysicalTargetCoverWeight432 T R sites r tree cutC tc rsel eE eG eL p lab γ:=
  p.loMass _ 1 (by norm_num)

variable (bsel X:ℕ)
local notation "D"=>actualOldAffinePrimitiveTrueProjectedRadius432 (step:=step) R bsel
local notation "DP"=>C0+max 2 D
variable (hodd:2*((step.L-1)/2)=step.L-1)
variable (ht:0<tc)(hrsel:0<rsel)(hbsel:rsel*Real.log (2/tc)≤(bsel:ℝ))
variable (β:ℂ)(g:ℝ)
variable (hExtraE:∀q k,E q k≠0→∀x∈eE q k,nativeSupDist (parent q) x≤X)
variable (hExtraG:∀q k,G q k≠0→∀x∈eG q k,nativeSupDist (parent q) x≤X)
variable (hExtraL:∀i,ratioPrice G O src β g w.loc (.linear i)≠0→∀x∈eL i,
  nativeSupDist (parent (w.loc i)) x≤X)
variable (kL kE kG:ℕ)
variable (hKL:max (DG+DP) X≤kL*p.B)
variable (hKE:max (max DG DE+DP) X≤kE*p.B)
variable (hKG:max (DG+DP) X≤kG*p.B)
local notation "α" k=>Real.exp (p.supportExponent*((k+k+1)^4:ℕ))
local notation "d"=>actualOldNativeColumnDist432 N M step.L

theorem actualOldRatioPhysicalTargetCoverMetricDomination432(ρ:ℝ)(hρ:0≤ρ)
    (lab:Γ↪RatioLabel Col Act)(γ:Γ)(hn:ratioPrice G O src β g w.loc (lab γ)≠0):
    actualOldRatioPhysicalTargetCoverWeight432 T R sites r tree cutC tc rsel eE eG eL p lab γ≤
      match lab γ with
      | .linear _=>α kL
      | .quadratic i j x l=>(α kE)^(l.length+1)*(α kG)*
          actualOldRatioOrderedMetricWeight432 d ρ (w.loc i) (w.loc j) (x::l):=by
  have hPrimitive:∀j x,x∈actualOldAffineProjectedPacket432 T
      (actualOldAffineColumnPrimitiveRead432 T cutC R sites r tree tc rsel j)→
      nativeSupDist (parent j) x≤D:=
    actualOldAffinePrimitiveTrueProjectedContainment432 T cutC hodd R tc rsel hLift sites r tree bsel ht hrsel hbsel
  have hPad:∀j x,x∈actualOldAffineProjectedPacket432 T (pad j)→nativeSupDist (parent j) x≤DP:=
    actualOldAffineProjectedNativePaddedRadius432 T cutC R sites r tree tc rsel D hPrimitive
  have hRL:∀i,ratioPrice G O src β g w.loc (.linear i)≠0→∀x∈readL i,
      nativeSupDist (parent (w.loc i)) x≤kL*p.B:=by
    intro i hn x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact ((actualOldLinearRatioProjectedPhysicalRadius432 T cutC R sites r tree tc rsel
        hLift D hPrimitive (w.loc i) x hx).trans (le_max_left _ _)).trans hKL
    · exact ((hExtraL i hn x hx).trans (le_max_right _ _)).trans hKL
  have hRE:∀q k,E q k≠0→∀x∈readE q k,nativeSupDist (parent q) x≤kE*p.B:=by
    intro q k hn x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact ((actualOldRatioProjectedDefectFactorRadius432 T R sites r tree cutC tc rsel hLift
        steps row v UF dchart cfrozen χfrozen DP hPad q k hn x hx).trans (le_max_left _ _)).trans hKE
    · exact ((hExtraE q k hn x hx).trans (le_max_right _ _)).trans hKE
  have hRG:∀q k,G q k≠0→∀x∈readG q k,nativeSupDist (parent q) x≤kG*p.B:=by
    intro q k hn x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact ((actualOldRatioProjectedTerminalGramFactorRadius432 T R sites r tree cutC tc rsel hLift
        steps row v UF dchart cfrozen χfrozen DP hPad q k hn x hx).trans (le_max_left _ _)).trans hKG
    · exact ((hExtraG q k hn x hx).trans (le_max_right _ _)).trans hKG
  exact actualOldRatioTargetMassMetricDomination432 G O src β g w.loc readL readE readG parent p kL kE kG
    (actualOldRatioDefectReadContainsEndpoints432 T R sites r tree cutC tc rsel eE)
    (actualOldRatioTerminalReadContainsEndpoints432 T R sites r tree cutC tc rsel eG)
    hRL hRE hRG d ρ (fun _ _=>dist_nonneg) hρ (lab γ) hn

end
end Step17Source.Occupied.Marked
