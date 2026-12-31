import XuGap.OriginalRawComparisonPrice944
import OriginalActualThreeListCompleteWick851

/-! Literal Rotation(4)/Regions(2) comparison reduction before W.
Raw canonical (creation/erasure) repeated coordinates have unit CAR
contact; the result is an antisymmetric symbol with distinct signed
labels and retained original provenance. No repeated endpoint
multiplicity in the actual native three-list path estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.MagneticFock947
open RawComparisonNormal944
open scoped BigOperators
variable {n : ℕ}

structure ComparisonOccurrence (n : ℕ) (Owner Read : Type*) where
  mode : Fin n
  creation : Bool
  origin : Owner
  reads : List Read

structure ComparisonBranch (n : ℕ) where
  coeff : ℂ
  signedSlots : List (RawComparisonSlot944 n)

def modeBranches (i : Fin n) : RawComparisonNormal944 → List (ComparisonBranch n)
  | .zero => []
  | .unit => [⟨1,[]⟩]
  | .creation => [⟨1,[(i,true)]⟩]
  | .erasure => [⟨1,[(i,false)]⟩]
  | .createErase => [⟨1,[(i,true),(i,false)]⟩,⟨1/2,[]⟩]
  | .eraseCreate => [⟨-1,[(i,true),(i,false)]⟩,⟨1/2,[]⟩]

def branchPrice (v : ℝ) (b : ComparisonBranch n) : ℝ :=
  ‖b.coeff‖ * v^b.signedSlots.length

/-- Cost equals the actual original six-state normal symbol price. -/
theorem modeBranch_price (i : Fin n) (v : ℝ) (k : RawComparisonNormal944) :
    ((modeBranches i k).map (branchPrice v)).sum =
      originalRawNormalPrice944 v k := by
  cases k <;> norm_num [modeBranches,branchPrice,originalRawNormalPrice944]

theorem modeBranch_distinct (i : Fin n) (k : RawComparisonNormal944)
    (b : ComparisonBranch n) (hb : b∈modeBranches i k) :
    b.signedSlots.Nodup ∧ ∀ z∈b.signedSlots,z.1=i := by
  cases k <;> simp [modeBranches] at hb <;> aesop

/-- Read the literal one-mode antisymmetrized comparison symbol.
Every retained two-letter branch uses the donor's anti-pair read,
not the ordered create*erase product. -/
def modeAntiRead (i : Fin n) (l : List (RawComparisonSlot944 n)) : RawComparisonOp n :=
  match l with
  | [] => 1
  | [z] => originalRawComparisonLetter944 i z.2
  | _ => originalRawAntiPair944 i

theorem modeBranches_read (i : Fin n) (k : RawComparisonNormal944) :
    ((modeBranches i k).map fun b=>b.coeff • modeAntiRead i b.signedSlots).sum =
      originalRawNormalRead944 i k := by
  cases k <;> simp [modeBranches,modeAntiRead,originalRawNormalRead944,
    originalRawComparisonLetter944,originalRawCreateEraseAnti944,originalRawEraseCreateAnti944]
  exact neg_one_smul ℂ (originalRawAntiPair944 i)

def branchJoin (a b : ComparisonBranch n) : ComparisonBranch n :=
  ⟨a.coeff*b.coeff,a.signedSlots++b.signedSlots⟩

def groupBranches (l : List (RawComparisonSlot944 n)) :
    List (Fin n) → List (ComparisonBranch n)
  | []=>[⟨1,[]⟩]
  | i::is=>
    (modeBranches i (originalRawOneModeNormal944 (originalRawModeLetters944 l i))).flatMap
      fun b=>(groupBranches l is).map (branchJoin b)

theorem groupedDistinct (l : List (RawComparisonSlot944 n)) (is : List (Fin n))
    (his:is.Nodup) (b:ComparisonBranch n) (hb:b∈groupBranches l is) :
    b.signedSlots.Nodup ∧ ∀ z∈b.signedSlots,z.1∈is := by
  induction is generalizing b with
  | nil=>
      simp [groupBranches] at hb
      subst b
      simp
  | cons i is ih=>
      simp only [groupBranches,List.mem_flatMap,List.mem_map] at hb
      obtain ⟨a,ha,c,hc,rfl⟩:=hb
      have ha' := modeBranch_distinct i _ a ha
      have hc' := ih (List.nodup_cons.mp his).2 c hc
      constructor
      · apply List.nodup_append.mpr
        refine ⟨ha'.1,hc'.1,?_⟩
        intro z hz w hw hzw
        subst hzw
        exact (List.nodup_cons.mp his).1 (ha'.2 z hz ▸ hc'.2 z hw)
      · intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact List.mem_cons.mpr (Or.inl (ha'.2 z hz))
        · exact List.mem_cons_of_mem _ (hc'.2 z hz)

def groupedRawSign (l : List (RawComparisonSlot944 n)) : List (Fin n) → ℂ
  | []=>1
  | i::is=>originalRawGroupSign944 i l *
     groupedRawSign (l.filter fun z=>!(z.1==i)) is

theorem groupedRawSign_norm (l:List (RawComparisonSlot944 n)) (is:List (Fin n)) :
    ‖groupedRawSign l is‖=1 := by
  induction is generalizing l with
  | nil=>simp [groupedRawSign]
  | cons i is ih=>simp [groupedRawSign,norm_mul,originalRawGroupSignNorm944,ih]

/-- Actual all change words are reduced TOGETHER. Do not separately
reduce each Q_j (would miss cross-region equal-coordinate contact). -/
def completeComparisonBranches {Owner Read : Type*}
    (raw : List (ComparisonOccurrence n Owner Read)) :
    List (ComparisonBranch n) :=
  let l:=raw.map fun a=>(a.mode,a.creation)
  (groupBranches l (List.finRange n)).map fun b=>
    {b with coeff := groupedRawSign l (List.finRange n)*b.coeff}

/-- Even if a pair disappears its original read and owner incidence
remain in every branch. The actual connected support builder uses this
complete list; only the kept signed slots enter the Wick key. -/
def completeComparisonReads {Owner Read : Type*}
    (raw : List (ComparisonOccurrence n Owner Read)) : List Read :=
  raw.flatMap ComparisonOccurrence.reads

def completeComparisonOrigins {Owner Read : Type*}
    (raw : List (ComparisonOccurrence n Owner Read)) : List Owner :=
  raw.map ComparisonOccurrence.origin

/-- First original occurrence of the surviving signed key, with
ALL other equal-mode occurrences still in the retained support. -/
def firstOccurrence {Owner Read : Type*}
    (raw : List (ComparisonOccurrence n Owner Read)) (z:RawComparisonSlot944 n) :
    Option (ComparisonOccurrence n Owner Read) :=
  raw.find? fun a=>a.mode==z.1 && a.creation==z.2

/-- The two distinct signed slot lists (incoming and comparison)
live in disjoint source banks. The raw centered marked list is
separate again; each of its canonical branches is distinct by
actual exterior basis construction. -/
def threeListKey {f : Type*} (raw : List f)
    (incoming comparison : List (f⊕f)) :
    List (OriginalActualThreeListArgumentMatrices948.ActualSlots f) :=
  raw.map Sum.inl ++ incoming.map (Sum.inr∘Sum.inl) ++ comparison.map (Sum.inr∘Sum.inr)

theorem threeListKey_distinct {f : Type*} (raw : List f)
    (incoming comparison : List (f⊕f))
    (hr:raw.Nodup) (hi:incoming.Nodup) (hc:comparison.Nodup) :
    (threeListKey raw incoming comparison).Nodup := by
  unfold threeListKey
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨hr.map Sum.inl_injective, hi.map (Sum.inr_injective.comp Sum.inl_injective), ?_⟩, hc.map (Sum.inr_injective.comp Sum.inr_injective), ?_⟩
  · intro a ha b hb; simp only [List.mem_map] at ha hb; rcases ha with ⟨x, _, rfl⟩; rcases hb with ⟨y, _, rfl⟩; simp
  · intro a ha b hb; simp only [List.mem_append, List.mem_map] at ha hb; rcases hb with ⟨y, _, rfl⟩; rcases ha with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> simp

#print axioms modeBranches_read
#print axioms modeBranch_price
#print axioms modeBranch_distinct
#print axioms groupedDistinct
#print axioms groupedRawSign_norm
#print axioms threeListKey_distinct
end Step17Source.Occupied.Marked
