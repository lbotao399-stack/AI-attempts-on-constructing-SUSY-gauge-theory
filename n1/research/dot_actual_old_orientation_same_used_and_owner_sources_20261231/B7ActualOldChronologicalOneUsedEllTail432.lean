import B7ActualOldChronologicalOneUsedStage432
import B7ActualOldNativeEllTail432

/-! Actual original old ordinary full-minus-cut base tails on
the SAME selected chart. Fine uses actual rawNative, output raw V,
same original signed channel map, same exact old incoming and
appended output gauge symbols, same cut R and R/L. Actual ordered
tail labels appear only once and remain optional even near B.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators
variable {N M:ℕ+}{Read J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common
local notation "Tree" => actualOldMeasuredPhysicalTree432 S
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w0" => actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A" => actualOldChronologicalOneUsedChart432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy

open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851
local notation "Hs" => actualOldDiagonalHistory432 C.gaugeHs
local notation "Ff"=>restrictActualRealMomentum (actualEllSymbol Hs C.row.σfine C.row.cdfine C.row.fineRoot)
local notation "Fc"=>restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep Hs C.gaugeStep)
  C.row.σout C.row.cdout C.row.outRoot)
local notation "LF" => {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 cut q.1 q.2}
local notation "LC" => {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 (cut/C.gaugeStep.L) q.1 q.2}
variable (β:ℂ)

/-- Fine tail uses actual raw U, not protected analytic Q,
copied Ubar or repaired reference. Hard protector is the
original product over every possible hard raw input and
all actual selector tests. It multiplies INSIDE the exponent.
No extra β/channel beyond this original signed coefficient. -/
def actualOldChronologicalFineTailExponent432
    (hard:(Used→ℝ)→ℝ)(z:Used→ℝ)(h:ActualFirstSignedChannel432)
    (p:RegisteredFace N.val)(q:LF):ℂ:=
  if hard z=0 then 0 else
    -β*(1/384:ℂ)*(hard z:ℂ)*
      (actualOldNativeEllPair432 Ff
        (actualOldOrdinarySignedNativeField432 N C.cutF (A.rawNative z) h)
        v.t v.rsel p q.val.1 q.val.2:ℂ)

/-- Output base subtracted in actual (10.9); corresponding
long tail carries the opposite sign, same actual raw V and
appended original old symbol and actual scaled cut R/L.
Output-only value has no fine hard protector. -/
def actualOldChronologicalCoarseTailExponent432
    (h:ActualFirstSignedChannel432)(p:RegisteredFace M.val)(q:LC):ℂ:=
  β*(1/384:ℂ)*
    (actualOldNativeEllPair432 Fc
      (actualOldOrdinarySignedNativeField432 M C.cutC V h)
      v.tc v.rsel p q.val.1 q.val.2:ℂ)

/-- True physical complete stored read roster pulled back from
the same signed channel used numerically; no new recanonical
route in original cut chart and no output-only test halo. -/
def actualOldChronologicalFineTailRead432(h:ActualFirstSignedChannel432)
    (p:RegisteredFace N.val)(q:LF):Finset (Link N.val):=
  (actualOldNativeEllPairRead432 v.t v.rsel p q.val.1 q.val.2).image
    (actualOldOrdinarySignedNativeStored432 C.cutF h)

def actualOldChronologicalCoarseTailRead432(h:ActualFirstSignedChannel432)
    (p:RegisteredFace M.val)(q:LC):Finset (Link M.val):=
  (actualOldNativeEllPairRead432 v.tc v.rsel p q.val.1 q.val.2).image
    (actualOldOrdinarySignedNativeStored432 C.cutC h)

end Step17Source.Occupied.Marked
