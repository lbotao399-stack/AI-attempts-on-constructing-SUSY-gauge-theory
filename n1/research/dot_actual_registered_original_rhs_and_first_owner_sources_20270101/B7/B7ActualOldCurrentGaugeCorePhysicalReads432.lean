import ActualOldReverseRawPredictorCompleteRead432
import B7ActualOldAnalyticMinQ432
import ActualOldRegisteredAnalyticRawPredictorReads432
import ActualOldOrdinarySelectedGuardReadReceipt432
import B7ActualOldOneUsedOptionalHaar432
import B7ActualOldOptionalDefaultOutsideB432
import ActualOldOccupiedPhysicalGuardedPrior432

/-! Literal current gauge per-key physical read layer on old
same raw chart. Original current default/analytic profiles
and moving raw likelihood have distinct source reads.
Exact raw Q and analytic min-Q routes, direct plaquette,
actual q flag incidence and full regular coordinate block.
Other true selected path and guard/affine/window metadata
must be unioned before graph. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualEnergyOccurrence851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

/-- Analytic min-Q itself has only true complete pair cost
paths and all connector paths, not raw-tag fallback. Any
actual protected branch/outer/eligibility checks are separate
original guards, not silently dropped. -/
def actualOldMinQPairReads432(y:Site m):Finset (Link n):=
  (Finset.univ:Finset (Patch×Patch×Order)).biUnion fun a=>
    (actualRouteReads (G.site y a.1) (G.pairPath y a.1 a.2.1 a.2.2)).toFinset

def actualOldMinQNumericalReads432(e:Link m):Finset (Link n):=
  actualOldMinQPairReads432 G e.1∪actualOldMinQPairReads432 G (advance e.1 e.2)∪
    (Finset.univ:Finset TagB).biUnion fun b=>
      (actualRouteReads (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2))).toFinset

theorem actualOldMinQNumericalReadEq432(U V:Config n)(e:Link m)
    (h:∀l∈actualOldMinQNumericalReads432 G e,U l=V l):
    actualOldAnalyticMinQ432 G U e=actualOldAnalyticMinQ432 G V e:=by
  have hL:rawPair432 G U e.1=rawPair432 G V e.1:=by
    funext i j o
    apply actualTransportReads
    intro l hl
    apply h
    unfold actualOldMinQNumericalReads432 actualOldMinQPairReads432
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨(i,j,o),Finset.mem_univ _,List.mem_toFinset.mpr hl⟩))
  have hR:rawPair432 G U (advance e.1 e.2)=rawPair432 G V (advance e.1 e.2):=by
    funext i j o
    apply actualTransportReads
    intro l hl
    apply h
    unfold actualOldMinQNumericalReads432 actualOldMinQPairReads432
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(i,j,o),Finset.mem_univ _,List.mem_toFinset.mpr hl⟩))
  have hConn:actualOldAnalyticMinConnector432 G U e=actualOldAnalyticMinConnector432 G V e:=by
    funext b
    have hLine:signedTransport U (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2))=
      signedTransport V (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2)):=by
      apply actualTransportReads
      intro l hl;apply h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩)
    unfold actualOldAnalyticMinConnector432 rawRootedMin432
    rw [hL,hR,hLine]
  have hA:actualOldAnalyticMinAverage432 G U e=actualOldAnalyticMinAverage432 G V e:=by
    unfold actualOldAnalyticMinAverage432
    rw [hConn]
  unfold actualOldAnalyticMinQ432
  rw [hA]

variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C]
variable (R:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
local notation "Pr"=>ActualOldOwnerProfileKey432 F B n

def actualOldCurrentFineFaceDirectReads432(p:F):Finset (Link n):=
  rawFacePhysicalReads432 (R.fx p,R.fμ p,R.fν p)

/-- Exact core numerical direct-default raw reads, outside
genuine whole B. The old selected Sf/Sn and covered/active
membership predicates plus hard/profile/negative tests are
retained separately as actual original branch source. -/
def actualOldCurrentDefaultRawReads432:Pr→Finset (Link n)
  | .inl p=>actualOldCurrentFineFaceDirectReads432 R p
  | .inr (.inl b)=>rawBondCompleteReads432 G (R.bond b)
  | .inr (.inr (.inl x))=>actualOldIncomingFlagCompleteReads432 x
  | .inr (.inr (.inr (.inl _)))=>∅
  | .inr (.inr (.inr (.inr _)))=>∅

def actualOldCurrentDefaultCoarseReads432:Pr→Finset (Link m)
  | .inr (.inl b)=>{R.bond b}
  | _=>∅

/-- Actual direct displacement/Haar chart reads a whole
physical coordinate block, not the raw U matrix at that
edge. Mean/window source and frozen inputs retained before
graph through actual w. -/
def actualOldCurrentDefaultCoordinateLink432:Pr→Finset (Link n)
  | .inr (.inr (.inr (.inl e)))=>{e}
  | .inr (.inr (.inr (.inr e)))=>{e}
  | _=>∅

def actualOldCurrentDefaultSiteTags432:Pr→Finset (Site m)
  | .inr (.inl b)=>{(R.bond b).1,advance (R.bond b).1 (R.bond b).2}
  | _=>∅
def actualOldCurrentDefaultBondTags432:Pr→Finset (Link m)
  | .inr (.inl b)=>{R.bond b}
  | _=>∅

/-- Actual analytic current six-row Q support follows the
literal registered possible M_n input roster. Its direct
numerical Q reads are min-Q, while the separate guard may
use the original moving predictor and actual tags. -/
def actualOldCurrentAnalyticRawQReads432(pot:C→Finset B)
    (p:RawRow F B C K):Finset (Link n):=
  (actualOldAnalyticRawPredictorReads432 pot p).biUnion
    (fun b=>actualOldMinQNumericalReads432 G (R.bond b))

def actualOldCurrentPhysicalCoordinateUsed432
    {I:Type}[Fintype I][DecidableEq I](w:Windows I (Link n×Fin 3))
    (links:Finset (Link n)):Finset I:=
  actualOldUsedCoordinates432 w links

end
end Step17Source.Occupied.Marked
