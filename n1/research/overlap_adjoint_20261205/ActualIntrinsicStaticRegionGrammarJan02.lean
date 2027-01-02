import ActualCorrectedIntrinsicRegionFiniteKeepJan02

/-! Full finite *potential* region grammar for the actual
chosen stage cutoff, before primary selection or any actual
global admissibility test. Identity numeric fields and empty
reads are shape-only here; actual local held source never
uses those coefficients. Do not apply actual delta-hit or
length filters here: they are rechecked by real local decoder. -/
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read Key I Seed:Type}
 [Fintype I][Nonempty I][DecidableEq I][DecidableEq Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
local notation "F0"=>(fun _=>1:Paper.GaugeField N)
local notation "R0"=>(fun _=>[]:(Paper.Lattice N×Fin 4)→List Read)
local notation "Reg0"=>(fun _=>none:ActualMidStoredLink432 N→Option (Fin 1))
local notation "j0"=>(0:Fin 1)
local notation "f"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "SIGN"=>actualOldHistorySymLiteralCumulativeHybridSignBank432
 C.spinHs C.spinStep C.cutF F0 F0 Reg0 1 R0 R0 R0 C.η C.K C.a
local notation "GRAPH"=>explicitHybridGraph T prior (fun (_:Unit)=>F0)
 (fun (_:Unit)=>F0) Reg0 R0 R0 R0 () 1
local notation "U"=>actualHybridMidField432 F0 F0 Reg0 1
local notation "read0"=>actualOldHybridSignReadMap432 R0 R0 R0 Reg0 1

/-- Same actual structural finite Fourier/power/graph grammar
as actualIntrinsicMasterRegionKeepJan02, but BEFORE its
physical geometric final length filter. Thus all actual
filtered local keeps are contained after the same shape
isomorphism. This is only potential label finiteness, not
an analytic estimate on unfiltered graph coefficients. -/
def actualIntrinsicStaticRegionKeepJan02(R d a b c:ℕ):
    ActualExplicitMasterRegionKeepJan02 T prior F0 F0 Reg0 R0 R0 R0 j0:=by
  let F:=actualIntrinsicSymmetricSignKeepJan02 C.spinHs U f C.η C.K C.a read0 1 R d
  let S:ActualIntrinsicPathKeepJan02 SIGN:=ActualIntrinsicPathKeepJan02.scale F (1/2)
  let P:ActualIntrinsicPathKeepJan02
      (actualOldHistorySymmetricProjectionBank432 C.spinHs U f C.η C.K read0 1 C.a):=
    ActualIntrinsicPathKeepJan02.scale
      (ActualIntrinsicPathKeepJan02.add ActualIntrinsicPathKeepJan02.one F) (1/2)
  let G0:=actualIntrinsicIncomingGraphKeepJan02 prior C.spinStep U read0 f C.a
  let G1:ActualIntrinsicPathKeepJan02 GRAPH:=actualIntrinsicStationaryCKeepJan02 _ _ G0 P
  exact ⟨S,G1,[],a,b,c⟩

variable (R d ad bare tail:ℕ)
local notation "K"=>actualIntrinsicStaticRegionKeepJan02 T prior R d ad bare tail
local notation "Sb"=>fixedNewestSign T (fun (_:Unit)=>F0) (fun (_:Unit)=>F0) ()
 Reg0 R0 R0 R0 j0 K.sKeep ()
local notation "Gb"=>fixedNewestGraph T prior (fun (_:Unit)=>F0) (fun (_:Unit)=>F0) ()
 Reg0 R0 R0 R0 j0 K.gKeep ()

/-- Every finite bare/tail/ad choice admitted by the original
same stage grammar before delta-hit filtering. The genuine
P4 complete raw spin-word check remains; no fake identity
word is substituted for a missing local physical region. -/
def actualIntrinsicStaticRegionSelectionsJan02:
    ActualExplicitMasterRegionSelectionsJan02 T prior F0 F0 Reg0 R0 R0 R0 j0:=by
  let ts:=actualBareRegionTermsThroughJan02 Sb.bank (fun _=>true) ad bare
  let rg:=fixedSignRegion T (fun (_:Unit)=>F0) (fun (_:Unit)=>F0) ()
    Reg0 R0 R0 R0 j0 K.sKeep ts [] ()
  exact ⟨K.sKeep,K.gKeep,ts,[],actualDressedRegionChoicesThroughJan02 Gb.bank
    (fun _=>true) rg (liftSpin spinJ) ad tail⟩

local notation "D"=>actualIntrinsicStaticRegionSelectionsJan02 T prior R d ad bare tail
local notation "Label"=>ActualIntrinsicRegionWordJan02 (S:=Seed)
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)

/-- Whole exact finite potential structural word list for one
actual raw owner key. All possible owner sets belong to the
separate actual physical cutoff key roster. No globally legal
outside completion needed to enumerate this source. -/
def actualIntrinsicStaticRegionWordsJan02(owner:Finset Seed):Finset Label:=by
  classical
  exact (Finset.univ:Finset (Fin D.choices.length)).image
    (actualExplicitMasterRegionAbsoluteChoiceJan02 T prior F0 F0 Reg0 R0 R0 R0 j0 D owner)

/-- Structural region raw degree bound from the actual chosen
finite bare/tail caps, useful for the static intrinsic leaf
carrier. Individual ad slot list length is ≤ ad+1 by the
true original generator. No total path order truncated here
beyond the literal chosen stage finite approximation. -/
def actualIntrinsicStaticRawWordBoundJan02:ℕ:=2*(bare+tail)

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
