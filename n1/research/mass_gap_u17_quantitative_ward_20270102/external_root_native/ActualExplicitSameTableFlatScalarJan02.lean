import ActualExplicitGaugeChartWithCopyQJan02
import B7ActualOldFlatFrameAndMeanTheorem432

/-! Candidate physical template's literal original (11.3) zero-wave
flat scalar, without the historical measured G/I state. T0 retains
the actual shared table topology and exact flat minimizer.
Proof replay pending native dependency closure. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPredictorTrueMean851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read Key I J:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
  C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)

def actualExplicitSameTableFlatGramJan02:
    Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ :=
  let T0:=T.exactFlatTable432
  let sites:Empty→Finset (NativeSite M.val):=actualOldEmptySeedSites432
  let rows:=actualOldOrdinarySelectedRowsOnPhysicalChart432 T0 C.gaugeHs C.row
    v C.cutC (T.exactFlatMeanNonzero432) cut sites r Tree (fun _=>1)
    dchart cfrozen χfrozen
  fullSelectedGram (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree) rows

def actualExplicitFlatNonTreeCountJan02:ℕ:=by
  classical
  exact (Finset.univ.filter fun e:Link N.val=>Tree e=false).card

/-- Exactly the original gauge scalar. uIn is TOTAL incoming logarithm.
Positive real Gram determinant on certified original flat branch; the
analytic β factor is continued from positive real β. -/
def actualExplicitGaugeFlatScalarJan02(uIn β:ℂ):ℂ:=
  let Ahat:=actualExplicitSameTableFlatGramJan02 P V T v cut r dchart cfrozen χfrozen
  Complex.exp uIn *
    (XuGap.actualOldComplexBondZ432 ((C.gaugeStep.κ:ℂ)*β)^(Fintype.card (Link M.val)))⁻¹ *
    (actualOldFlatHaarGaussian432 β)^(actualExplicitFlatNonTreeCountJan02 P) *
    ((Real.sqrt Ahat.det:ℝ):ℂ)⁻¹

/-- Actual same old flat Fourier cell Gram; the template has the
literal common spin↔gauge history compatibility fields. Finite all-AP
physical matrix equality remains a genuine Fourier receipt. -/
def actualExplicitFlatOccupiedLogJan02(ap:Fin 4→Bool):ℝ:=
  (3/2:ℝ)*∑k:Fin 4→Fin M.val,
    Real.log ((actualHistoryCellGram C.gaugeStep C.gaugeHs.reverse
      (actualOldPhysicalMomentum432 ap k)).det).re

def actualExplicitGaugeOccupiedFlatScalarJan02(uIn β:ℂ)(ap:Fin 4→Bool):ℂ:=
  actualExplicitGaugeFlatScalarJan02 P V T v cut r dchart cfrozen χfrozen uIn β *
    Complex.exp (actualExplicitFlatOccupiedLogJan02 P ap)

end Step17Source.Occupied.Marked
