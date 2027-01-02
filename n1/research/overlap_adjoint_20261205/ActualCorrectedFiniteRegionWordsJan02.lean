import ActualOldCumulativeDressedDuhamelWords432
import ActualOldPhysicalReadToken432
import Mathlib.Data.Fin.Tuple.Basic

/-! Source-only exhaustive finite degree truncation on literal
original finite selected sign/graph path banks. All ordered
primitive labels and CAR branch ordinals retained. No numerical
coefficient test. The structural changed-delta keep must be the
actual same-path region-hit keep (or full list with exact zero
misses accounted separately), not independent numerical choices. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped Matrix BigOperators

section Enumeration
variable {X : Type}
def actualOrderedWordsExactJan02 (xs : List X) : ℕ → List (List X)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x=>(actualOrderedWordsExactJan02 xs n).map (List.cons x)

def actualOrderedWordsThroughJan02 (xs : List X) (n : ℕ) : List (List X) :=
  (List.range (n+1)).flatMap (actualOrderedWordsExactJan02 xs)

theorem actualOrderedWordsExactMemJan02
    (xs : List X) (n : ℕ) (w : List X) :
    w∈actualOrderedWordsExactJan02 xs n ↔
      w.length=n ∧ ∀x∈w,x∈xs := by
  induction n generalizing w with
  | zero=>cases w <;> simp [actualOrderedWordsExactJan02]
  | succ n ih=>
    cases w with
    | nil=>simp [actualOrderedWordsExactJan02]
    | cons x xs' =>
      simp [actualOrderedWordsExactJan02,ih,List.mem_flatMap, List.mem_map,
        List.cons.injEq, and_assoc, Nat.succ.injEq]

/-- Exact dependent finite Cartesian product, one original choice
per raw letter. The empty original word has precisely one tuple. -/
def actualFinWordChoicesJan02 :
    {n : ℕ} → {A : Fin n → Type} → (∀i,List (A i)) →
      List (∀i,A i)
  | 0,_,_=>[fun i=>Fin.elim0 i]
  | n+1,_,xs=> (xs 0).flatMap fun a=>
      (actualFinWordChoicesJan02 (fun i:Fin n=>xs i.succ)).map
        (fun w=>Fin.cons a w)
end Enumeration

section AdRoutes
variable {Slot Step : Type}
structure ActualFiniteAdRouteJan02 (Slot Step : Type) where
  degree : ℕ
  slots : Fin (degree+1)→Slot
  steps : Fin degree→Step

def actualFiniteAdRoutePrependJan02 (r : ActualFiniteAdRouteJan02 Slot Step)
    (o : Slot) (s : Step) : ActualFiniteAdRouteJan02 Slot Step :=
  ⟨r.degree+1,Fin.cons o r.slots,Fin.cons s r.steps⟩

/-- Generate backwards from the actual input letter. A valid
chosen single CAR branch has a unique continuing output; all
ordered step labels are retained, even repeated equal values. -/
def actualFiniteAdRoutesExactJan02 (next : Slot→List (Slot×Step))
    (input : Slot) : ℕ → List (ActualFiniteAdRouteJan02 Slot Step)
  | 0 => [⟨0,fun _=>input,Fin.elim0⟩]
  | n+1 => (actualFiniteAdRoutesExactJan02 next input n).flatMap fun r=>
      (next (r.slots 0)).map fun p=>actualFiniteAdRoutePrependJan02 r p.1 p.2

def actualFiniteAdRoutesThroughJan02 (next : Slot→List (Slot×Step))
    (input : Slot) (n : ℕ) : List (ActualFiniteAdRouteJan02 Slot Step) :=
  (List.range (n+1)).flatMap (actualFiniteAdRoutesExactJan02 next input)
end AdRoutes

section ActualWords
variable {F Read : Type} [Fintype F][DecidableEq F][LinearOrder F]
variable (A : PathMatrix F F)
local instance (i j:F) : Fintype (A.Path i j) := A.finite i j

/-- Exactly the original physical opposite-signed same-coordinate
CAR pairing, no coefficient-dependent condition. -/
def actualStructuralCARPairJan02 : SignedSlot F→SignedSlot F→Bool
  | .inl i,.inr j=>decide (i=j)
  | .inr i,.inl j=>decide (i=j)
  | _,_=>false

theorem actualStructuralCARPairExactJan02 (x y : SignedSlot F) :
    actualCARPairing x y =
      if actualStructuralCARPairJan02 x y then 1 else 0 := by
  classical
  cases x <;> cases y <;>
    simp [actualStructuralCARPairJan02,actualCARPairing,actualComparisonHalfCAR,eq_comm] <;>
    split <;> simp_all <;> norm_num

/-- Literal distinct terms of [xy,z], each signed branch kept
even when both branches reach the same output. -/
def actualStructuralCAROutputJan02 (q : SignedSlot F×SignedSlot F)
    (input : SignedSlot F) (right : Bool) : Option (SignedSlot F) :=
  if right then
    if actualStructuralCARPairJan02 q.1 input then some q.2 else none
  else
    if actualStructuralCARPairJan02 q.2 input then some q.1 else none

def actualBareQuadRosterJan02 : List (ActualOldSameBareQuadPath432 A) := by
  classical
  exact ((Finset.univ : Finset (Bool×F×F×F)).toList).flatMap
    fun a=>((Finset.univ : Finset (A.Path a.2.1 a.2.2.2)).toList).map
      fun p=>⟨(a.1,a.2.1,a.2.2.1),a.2.2.2,p⟩

def actualNumberQuadRosterJan02 : List (ActualOldNumberQuadPath432 A) := by
  classical
  exact ((Finset.univ : Finset (F×F)).toList).flatMap
    fun a=>((Finset.univ : Finset (A.Path a.1 a.2)).toList).map
      fun p=>⟨a.1,a.2,p⟩

def actualBareAdNextJan02 (input : SignedSlot F) :
    List (SignedSlot F×ActualOldSameBareAdStep432 A) :=
  (actualBareQuadRosterJan02 A).flatMap fun q=>
    [false,true].filterMap fun b=>
      (actualStructuralCAROutputJan02 (actualOldSameBareQuadSlots432 q) input b).map
        (fun out=>(out,⟨q,b⟩))

def actualNumberAdNextJan02 (input : SignedSlot F) :
    List (SignedSlot F×ActualOldNumberAdStep432 A) :=
  (actualNumberQuadRosterJan02 A).flatMap fun q=>
    [false,true].filterMap fun b=>
      (actualStructuralCAROutputJan02 q.slots input b).map
        (fun out=>(out,⟨q,b⟩))

def actualBareAdThroughJan02 (input : SignedSlot F) (n : ℕ) :
    List (SignedSlot F×ActualOldSameBareAdExpPath432 A) :=
  (actualFiniteAdRoutesThroughJan02 (actualBareAdNextJan02 A) input n).map
    fun r=>(r.slots 0,⟨r.degree,r.slots,r.steps⟩)

def actualNumberAdThroughJan02 (input : SignedSlot F) (n : ℕ) :
    List (SignedSlot F×ActualOldNumberAdExpPath432 A) :=
  (actualFiniteAdRoutesThroughJan02 (actualNumberAdNextJan02 A) input n).map
    fun r=>(r.slots 0,⟨r.degree,r.slots,r.steps⟩)

/-- Use the actual structural delta-hit filter on the literal
full quad roster. Do not select arbitrary separate word lists. -/
variable (bareHit : ActualOldSameBareQuadPath432 A→Bool)
variable (numberHit : ActualOldNumberQuadPath432 A→Bool)

def actualBareDuhamelRosterJan02 (adDegree : ℕ) :
    List (ActualOldSameBareDuhamelPath432 A) :=
  ((actualBareQuadRosterJan02 A).filter bareHit).flatMap fun q=>
    let v:=actualOldSameBareQuadSlots432 q
    (actualBareAdThroughJan02 A v.1 adDegree).flatMap fun l=>
      (actualBareAdThroughJan02 A v.2 adDegree).map fun r=>
        ⟨q,l.1,r.1,l.2,r.2⟩

def actualNumberDuhamelRosterJan02 (adDegree : ℕ) :
    List (ActualOldNumberDuhamelPath432 A) :=
  ((actualNumberQuadRosterJan02 A).filter numberHit).flatMap fun q=>
    (actualNumberAdThroughJan02 A q.slots.1 adDegree).flatMap fun l=>
      (actualNumberAdThroughJan02 A q.slots.2 adDegree).map fun r=>
        ⟨q,l.1,r.1,l.2,r.2⟩

/-- Original P4 on the COMPLETE raw rotation word, not separately
on each quadratic generator. Exact structural zero can be
discarded before numerical evaluation. -/
def actualBareRegionTermsThroughJan02 (adDegree wordDegree : ℕ) :
    List (List (ActualOldSameBareDuhamelPath432 A)) := by
  classical
  exact (actualOrderedWordsThroughJan02
    (actualBareDuhamelRosterJan02 A bareHit adDegree) wordDegree).filter
      (fun w=>actualRotationProjectedWord (w.flatMap fun p=>[p.outL,p.outR]))

variable (R : ActualOldSelectedDuhamelRegion432 F Read)
variable (J : Matrix F F ℂ)

/-- One genuine original rotation ordinal, all its dependent
actual number-ad routes and all ordered actual number-tail words.
Numerical scalar I difference remains its separate closed SL. -/
def actualDressedRegionChoicesThroughJan02
    (adDegree tailDegree : ℕ) : List (ActualOldDressedRegionChoice432 R J A) :=
  (List.finRange R.terms.length).flatMap fun i=>
    (actualFinWordChoicesJan02 (fun j:Fin
      (actualOldRotationChosenReadWord432 R J i).term.2.length=>
        actualNumberAdThroughJan02 A
          ((actualOldRotationChosenReadWord432 R J i).term.2.get j)
          adDegree)).flatMap fun q=>
      (actualOrderedWordsThroughJan02
        (actualNumberDuhamelRosterJan02 A numberHit adDegree) tailDegree).map
          fun t=>⟨i,q,t⟩

end ActualWords

section PhysicalDelta
open XuGap.ActualFiniteSU2OverlapU01
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
variable {N M : ℕ+} {F : Type} [Fintype F][DecidableEq F]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "Read" => OldPhysicalRead (N:=N) (M:=M)
variable (cutN : Paper.Lattice N) {q : ℕ}
variable (regionOf : ActualMidStoredLink432 N→Option (Fin q)) (j : Fin q)

/-- Literal underlying stored link decision token on EACH
actual hybrid field link. It is the true native raw read
already in the corrected fine/repaired owner closure. Keep
all original query/negative reads after it. -/
def actualCorrectedRegionStoredQueryJan02
    (query : (Paper.Lattice N×Fin 4)→List Read)
    (e : Paper.Lattice N×Fin 4) : List Read :=
  .raw ((siteEquiv N cutN).symm e.1,e.2)::query e

/-- Direct actual physical hit. Other raw closure reads may
also produce a safe overcount, but no numerical-value test. -/
def actualCorrectedRegionPhysicalHitJan02 : Read→Bool
  | .raw e=>decide (regionOf (siteEquiv N cutN e.1,e.2)=some j)
  | _=>false

variable (A1 A0 : PathMatrix F F)
variable (shape : ∀i l,A1.Path i l≃A0.Path i l)
variable (r1 : ActualPathReadRegistry432 A1 Read)
variable (r0 : ActualPathReadRegistry432 A0 Read)

def actualCorrectedBareDeltaPhysicalHitJan02
    (v : ActualOldSameBareQuadPath432 A1) : Bool :=
  (actualOldSameBareQuadReads432 r1 v++
    actualOldSameBareQuadReads432 r0 (actualOldSameBareQuadRelabel432 A1 A0 shape v)).any
      (actualCorrectedRegionPhysicalHitJan02 cutN regionOf j)

def actualCorrectedNumberDeltaPhysicalHitJan02
    (v : ActualOldNumberQuadPath432 A1) : Bool :=
  (actualOldNumberQuadReads432 r1 v++
    actualOldNumberQuadReads432 r0 (actualOldNumberQuadPull432 shape v)).any
      (actualCorrectedRegionPhysicalHitJan02 cutN regionOf j)

end PhysicalDelta
end Step17Source.Occupied.Marked
