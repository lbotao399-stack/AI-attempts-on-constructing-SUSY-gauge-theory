import ActualOldPhysicalSelectedGraphParity432
import ActualOldRatioActualSelectedCopyComponent432

/-! Literal selected post-Wick unit on ordinary ratio/other
optional keys, and product depends only on actual numbered
incoming copies. Source pin: original public selected post
shape-scalar consumer blob 6907fa8681ba2b5a5f7c683d68d634f5c5789e29.
The missing imported post module is not independently replayed.
No local first divisor definition is invented here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
open OriginalActualCompletePathMatrix948
open scoped BigOperators
noncomputable section
variable {G:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:PathMatrix G G)
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
local notation "Copy"=>ActualIncomingRegularCopy mult
variable (B:Finset Seed)(Ks:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult B Ks O
local notation "Key"=>ActualSelectedGasKey Bank

def actualOldRatioPostNumberedCopy432(i:Key):Option Copy:=
  match i.val with
  | .inr (.inr (.inr p))=>some p
  | _=>none

/-- Exact original post factor by its genuine numbered incoming
copy. This is only a decoder rebind; scalar coefficient and
ordered exterior word are the existing actual occurrence. -/
def actualOldRatioPostCopyValue432(h:ℝ)(p:Copy):GraphExt G:=
  match p.1 with
  | .inr (.inl r)=>actualPostGraphWeightedOccurrence D h r
  | .inr (.inr r)=>actualClosedScalarOccurrence SLog r
  | .inl _=>1

theorem actualOldRatioPostNumberedCopyValue432(h:ℝ)(i:Key):
    actualSelectedPostWickOccurrence D SLog mult B Ks O h i=
      (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O i).elim 1
        (actualOldRatioPostCopyValue432 D SLog mult h):=by
  rcases i with ⟨i,hi⟩
  rcases i with b|(k|(q|p))
  · rfl
  · rfl
  · rfl
  · rcases p with ⟨e,j⟩
    rcases e with e|(d|s) <;> rfl

theorem actualOldRatioPostCopyEven432(h:ℝ)(p:Copy):
    actualOldExteriorParity432 0 (actualOldRatioPostCopyValue432 D SLog mult h p):=by
  rcases p with ⟨e,j⟩
  rcases e with e|(d|s)
  · exact actualOldExteriorOneParity432
  · exact actualOldPostGraphOccurrenceParity432 D h d
  · exact actualOldClosedScalarOccurrenceParity432 SLog s

theorem actualOldRatioPostCopyListEq432(h:ℝ)(keys:List Key):
    (keys.map (actualSelectedPostWickOccurrence D SLog mult B Ks O h)).prod=
      ((keys.filterMap (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O)).map
        (actualOldRatioPostCopyValue432 D SLog mult h)).prod:=by
  induction keys with
  | nil=>rfl
  | cons i is ih=>
    simp only [List.map_cons,List.prod_cons,actualOldRatioPostNumberedCopyValue432,ih]
    cases ht:actualOldRatioPostNumberedCopy432 D SLog mult B Ks O i <;>
      simp [List.filterMap_cons,ht]

/-- A permutation of the same genuine numbered post-copy list
has the same ordered exterior product because EVERY selected
actual factor is even. No general exterior commutativity. -/
theorem actualOldRatioPostCopyPerm432(h:ℝ)(a b:List Copy)(hp:a.Perm b):
    (a.map (actualOldRatioPostCopyValue432 D SLog mult h)).prod=
      (b.map (actualOldRatioPostCopyValue432 D SLog mult h)).prod:=by
  induction hp with
  | nil=>rfl
  | cons p hp ih=>simp only [List.map_cons,List.prod_cons,ih]
  | swap p q l=>
    simp only [List.map_cons,List.prod_cons,←mul_assoc]
    have he:=actualOldExteriorParityCross432 0 0
      (actualOldRatioPostCopyValue432 D SLog mult h q)
      (actualOldRatioPostCopyValue432 D SLog mult h p)
      (actualOldRatioPostCopyEven432 D SLog mult h q)
      (actualOldRatioPostCopyEven432 D SLog mult h p)
    simpa using congrArg (fun r=>r*(l.map
      (actualOldRatioPostCopyValue432 D SLog mult h)).prod) he
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

variable (O':Finset Optional)
theorem actualOldRatioPostSameNumberedCopies432(h:ℝ)
    (keys:List Key)(keys':List (ActualSelectedGasKey (actualOccupiedSelectedBank mult B Ks O')))
    (hP:(keys.filterMap (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O)).Perm
      (keys'.filterMap (actualOldRatioPostNumberedCopy432 D SLog mult B Ks O'))):
    (keys.map (actualSelectedPostWickOccurrence D SLog mult B Ks O h)).prod=
      (keys'.map (actualSelectedPostWickOccurrence D SLog mult B Ks O' h)).prod:=by
  rw [actualOldRatioPostCopyListEq432,actualOldRatioPostCopyListEq432]
  exact actualOldRatioPostCopyPerm432 D SLog mult h _ _ hP

end
end Step17Source.Occupied.Marked
