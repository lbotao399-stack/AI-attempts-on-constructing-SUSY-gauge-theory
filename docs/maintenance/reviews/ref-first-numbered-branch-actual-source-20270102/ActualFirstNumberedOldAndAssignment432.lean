import ActualFirstNumberedSourceBlocks432
import ActualOldInheritedChosenBasisProvenance432
import Step05ActualThreeListConcreteSourceExpansion432
import Step05ActualConcretePhysicalThreeListBranchRead432

/-! Exact original chosen OLD basis term and fully numbered
source branch to original valid finite path-assignment payload.
Source candidate: the original typed selected Old occurrence
list and external chosen splits remain the actual physical inputs. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open OriginalActualThreeListArgumentMatrices948 OriginalActualCompletePathMatrix948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualPathMatrixWickRead851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open Paper.ActualAuthorGeneratedExteriorRead432
open scoped BigOperators
variable {V f Mark:Type*}[DecidableEq V][Fintype f][LinearOrder f]
  [LinearOrder (SignedSlot f)][Fintype Mark][LinearOrder Mark]

abbrev OldBasis432(f:Type*):=Finset (SignedSlot f)
abbrev OldExt432(f:Type*):=ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)
abbrev NumberedOldFactor432(V f Mark:Type*):=V×(Finset Mark→OldExt432 f)

/-- The same recursion as actualOldInheritedChosenProvenance432,
but each original local coefficient remains at its actual origin.
A structural collision or illegal marked split is zero; empty
basis still has a scalar factor/origin. All canonical/external
signs are multiplied exactly once in the global fixed scalar. -/
def actualNumberedOldBranch432(odd:Mark→Bool):
    List (NumberedOldFactor432 V f Mark)→Finset Mark→List (Finset Mark×Finset Mark)→
      OldBasis432 f→List (OldBasis432 f×OldBasis432 f)→
      Option (ℂ×List (ActualNumberedBlockWord432 V (SignedSlot f)))
  | [],S,[],A,[]=>if S=∅∧A=∅ then some (1,[]) else none
  | p::rest,S,(I,J)::cs,A,(B,C)::bs=>
    if Disjoint I J∧I∪J=S ∧ Disjoint B C∧B∪C=A then
      (actualNumberedOldBranch432 odd rest J cs C bs).map fun q=>
        (actualExternalProductSign odd I J*
          actualOutputCoefficient A (actualOutputBasis B*actualOutputBasis C)*q.1,
          ⟨actualOutputCoefficient B (p.2 I),B.sort,{p.1}⟩::q.2)
    else none
  | _,_,_,_,_=>none

/-- The same original complete positional basis split roster;
invalid tuples contribute zero and are discarded structurally,
never by a numerical coefficient test. -/
def actualNumberedOldBasisRoster432:
    ℕ→List (List (OldBasis432 f×OldBasis432 f))
  | 0=>[[]]
  | k+1=>(Finset.univ:Finset (OldBasis432 f×OldBasis432 f)).toList.flatMap
      fun bc=>(actualNumberedOldBasisRoster432 k).map (List.cons bc)

def actualNumberedOldBranches432(odd:Mark→Bool)
    (w:List (NumberedOldFactor432 V f Mark))(S:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:OldBasis432 f):
    List (ℂ×List (ActualNumberedBlockWord432 V (SignedSlot f))):=
  (actualNumberedOldBasisRoster432 w.length).filterMap
    (actualNumberedOldBranch432 odd w S cs A)

structure ActualFirstNumberedBranch432(V f:Type*) where
  raw:List (ActualNumberedBlockWord432 V f)
  old comp:List (ActualNumberedBlockWord432 V (SignedSlot f))
  fixedSign:ℂ

def firstNumberedBranchTagged432(b:ActualFirstNumberedBranch432 V f):
    List (ActualSlots f×Finset V):=
  (numberedBlockWord432 b.raw).map (fun p=>(.inl p.1,p.2))++
  (numberedBlockWord432 b.old).map (fun p=>(.inr (.inl p.1),p.2))++
  (numberedBlockWord432 b.comp).map (fun p=>(.inr (.inr p.1),p.2))

def firstNumberedBranchScalar432(b:ActualFirstNumberedBranch432 V f):ℂ:=
  b.fixedSign*numberedBlockScalar432 b.raw*numberedBlockScalar432 b.old*
    numberedBlockScalar432 b.comp

def firstNumberedBranchKey432(b:ActualFirstNumberedBranch432 V f)
    (hr:((numberedBlockWord432 b.raw).map Prod.fst).Nodup)
    (ho:((numberedBlockWord432 b.old).map Prod.fst).Nodup)
    (hc:((numberedBlockWord432 b.comp).map Prod.fst).Nodup):
    Fin (threeListKey ((numberedBlockWord432 b.raw).map Prod.fst)
      ((numberedBlockWord432 b.old).map Prod.fst)
      ((numberedBlockWord432 b.comp).map Prod.fst)).length ↪ ActualSlots f:=
  actualThreeListKeyEmbedding432 _ _ _ hr ho hc

/-- Complete positional source-origin word. By the exact definition
of threeListKey, its first projection is the original Wick key
before using the canonical matching signs. Scalar-only blocks remain
in the original source occurrence roster. -/
def firstNumberedBranchOrigin432(b:ActualFirstNumberedBranch432 V f)
    (i:Fin (firstNumberedBranchTagged432 b).length):Finset V:=
  ((firstNumberedBranchTagged432 b).get i).2

variable {c:Type*}[Fintype c][LinearOrder (SignedSlot c)]
variable (b:ActualFirstNumberedBranch432 V f)
variable (hr:((numberedBlockWord432 b.raw).map Prod.fst).Nodup)
  (ho:((numberedBlockWord432 b.old).map Prod.fst).Nodup)
  (hc:((numberedBlockWord432 b.comp).map Prod.fst).Nodup)
variable (O:PathMatrix (ActualSlots f) (SignedSlot c))
variable (C:PathMatrix (ActualSlots f) (ActualSlots f))
local notation "key" => firstNumberedBranchKey432 b hr ho hc
local notation "len" => (threeListKey ((numberedBlockWord432 b.raw).map Prod.fst)
  ((numberedBlockWord432 b.old).map Prod.fst)
  ((numberedBlockWord432 b.comp).map Prod.fst)).length
local instance (i:Fin len):Fintype (OpenOccurrence key O i):=by
  letI:∀j:SignedSlot c,Fintype (O.Path (key i) j):=fun j=>O.finite (key i) j
  infer_instance
local instance (i j:Fin len):Fintype (C.Path (key i) (key j)):=C.finite _ _

/-- Existing valid-path payload sums original WickRecord matches;
no second matching sign, and each actual assignment occurs once.
The original weighted input counts h once per surviving source
slot. Pair kernel itself retains its genuine division by h². -/
def firstNumberedAssignmentPayload432(h:ℝ)(out:Finset (SignedSlot c))
    (d:∀i,ActualWickPhysicalChoice key O C i):ℂ:=
  (h:ℂ)^len*firstNumberedBranchScalar432 b*
    generatedActualPayload (openCoefficient key O) (fun i j=>pairCoefficient key C i (key j))
      (fun _ p=>p.1) h out d

def firstNumberedAssignmentRoster432 :
    Finset (∀i,ActualWickPhysicalChoice key O C i):=by
  classical
  exact Finset.univ


section ConcreteRoster
variable {N:ℕ+}
def actualChosenComparisonRegions432 {σ:Type*}:
    List (List (ComparisonNumberedTerm432 V σ))→List (List (ComparisonNumberedTerm432 V σ))
  | []=>[[]]
  | q::qs=>q.flatMap fun t=>(actualChosenComparisonRegions432 qs).map (List.cons t)

/-- Original ordered region choices, actual raw site bases and
actual legal old chosen basis splits. Every list occurrence
remains positional. The same actual physical raw mode and
complete selected Old/Comparison occurrence records are inputs. -/
def actualFirstNumberedBranchRoster432
    (rawU:Paper.GaugeField (N*2))(raw:List (RawNumberedOccurrence432 V N))
    (odd:Mark→Bool)(old:List (NumberedOldFactor432 V (Slot N) Mark))
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (comparison:List (List (ComparisonNumberedTerm432 V (Slot N)))):
    List (ActualFirstNumberedBranch432 V (Slot N)):=by
  classical
  exact (actualNumberedRawWords432 rawU raw).flatMap fun a=>
    (Finset.univ:Finset (OldBasis432 (Slot N))).toList.flatMap fun B=>
      (actualNumberedOldBranches432 odd old S cs B).flatMap fun b=>
        (actualChosenComparisonRegions432 comparison).flatMap fun t=>
          (actualNumberedComparisonWords432 t).map fun q=>
            {raw:=a,old:=b.2,comp:=actualComparisonOriginalScalarBlocks432 t++q,
             fixedSign:=actualNumberedRawGroupingSign432 raw*b.1*
                actualNumberedComparisonGroupSign432 t}
end ConcreteRoster

end Step17Source.Occupied.Marked.OlderReferenceFirst
