import ActualOldPhysicalForceTwoCarrierRoster432
import ActualOldCompleteMarkedSelectedAssignment432

/-! Genuine finite truncation of the first old microscopic
equation marks, not an arbitrary list of scalar coefficient
records. The unbounded grouped block count remains a separate
countable limit. All ordered intermediate site labels and
both physical positive-plaquette carrier roles are retained. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n k:ℕ}[NeZero n]
/-- Exact original path labels truncated only in grouped block j.
The final remainder index and every original intermediate
site index are still independently enumerated. -/
abbrev ActualOldFiniteGroupedLabel432 (n k J:ℕ):=
  Σ j:Fin (J+1),Fin k × (Fin (j.val+1)→Site n)

def actualOldFiniteGroupedLabelDecode432 {J:ℕ}
    (p:ActualOldFiniteGroupedLabel432 n k J):ActualOldGroupedSignPath n k:=
  ⟨p.1.val,p.2.1,p.2.2⟩

def actualOldFiniteGroupedLabelEncode432 {J:ℕ}
    (p:ActualOldGroupedSignPath n k)(h:p.j≤J):ActualOldFiniteGroupedLabel432 n k J:=
  ⟨⟨p.j,Nat.lt_succ_of_le h⟩,p.r,p.mid⟩

theorem actualOldFiniteGroupedLabel_decode_encode432 {J:ℕ}
    (p:ActualOldGroupedSignPath n k)(h:p.j≤J):
    actualOldFiniteGroupedLabelDecode432 (actualOldFiniteGroupedLabelEncode432 p h)=p:=by
  cases p
  rfl

theorem actualOldFiniteGroupedLabel_encode_decode432 {J:ℕ}
    (p:ActualOldFiniteGroupedLabel432 n k J):
    actualOldFiniteGroupedLabelEncode432 (actualOldFiniteGroupedLabelDecode432 p)
      (Nat.le_of_lt_succ p.1.isLt)=p:=by
  rcases p with ⟨⟨j,hj⟩,r,mid⟩
  rfl

abbrev ActualOldFiniteE1Label432 (n k J:ℕ):=
  Fin 3×Fin 2×Slot n×ActualOldFiniteGroupedLabel432 n k J

abbrev ActualOldFiniteE2TraceLabel432 (n k J:ℕ):=
  Fin 4×Fin 3×Fin 2×Slot n×ActualOldFiniteGroupedLabel432 n k J

abbrev ActualOldFiniteE2TripleLabel432 (n k J:ℕ):=
  Fin 4×Slot n×Slot n×Slot n×Slot n×ActualOldFiniteGroupedLabel432 n k J

/-- The two true singleton branches are separately tagged
(trace and ordinary row). The third contains literal ordered
three exterior slots with the internal charge index. -/
abbrev ActualOldFiniteE2EquationLabel432 (n k J:ℕ):=
  ActualOldFiniteE2TraceLabel432 n k J⊕
    (ActualOldFiniteE2TraceLabel432 n k J⊕ActualOldFiniteE2TripleLabel432 n k J)

def actualOldFiniteE1Equation432 {J:ℕ}:
    ActualOldFiniteE1Label432 n k J→ActualOldEquationRawPath n k
  | (a,b,i,d)=>.e1 a b i (actualOldFiniteGroupedLabelDecode432 d)

def actualOldFiniteE2Equation432 {J:ℕ}:
    ActualOldFiniteE2EquationLabel432 n k J→ActualOldEquationRawPath n k
  | .inl (ν,a,b,q,d)=>.e2Trace ν a b q (actualOldFiniteGroupedLabelDecode432 d)
  | .inr (.inl (ν,a,b,i,d))=>.e2Row ν a b i (actualOldFiniteGroupedLabelDecode432 d)
  | .inr (.inr (ν,i,j,l,q,d))=>.e2Triple ν i j l q (actualOldFiniteGroupedLabelDecode432 d)

/-- Actual old E2 finite index uses genuine incident positive
plaquette subtype times the two distinct physical carriers.
No E2 terms enter the E1 roster. The choice of which is the
physical equation selected by the source, not inferred from
numerical vanishing. -/
abbrev ActualOldFiniteE2PhysicalLabel432 (x:Site n)(k J:ℕ):=
  ActualOldFiniteE2EquationLabel432 n k J⊕(ActualOldPhysicalForceLabel432 x×Bool)

variable (D:ActualOldStartupFlagGeometry432 (n:=n))(x:Site n)
def actualOldFiniteE1Mark432 {J:ℕ}
    (p:ActualOldFiniteE1Label432 n k J):ActualOldCompleteRawMark432 D x k:=
  .equation (actualOldFiniteE1Equation432 p)

def actualOldFiniteE2Mark432 {J:ℕ}:
    ActualOldFiniteE2PhysicalLabel432 x k J→ActualOldCompleteRawMark432 D x k
  | .inl e=>.equation (actualOldFiniteE2Equation432 e)
  | .inr (f,c)=>actualOldPhysicalForceMark432 D x f c

end
end XuGap.ActualMicroscopicRowsU01

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 XuGap.OriginalMeasure.Occupied
open OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (follower:List (Slot N.val))(followerRead:List Read)

/-- Structural selection: one existing touched owner, and a
true noncollided canonical raw word. Numerical coefficient
zero is NOT a reason to remove a label. This mask may further
be restricted by the actual complete component graph. -/
def actualOldFirstFiniteRawAdmitted432
    (mark:ActualOldCompleteRawMark432 D x k):Prop:=
  (∀B p,actualOldCompleteMarkOwner432 D mark=some (B,p)→B∈R.owners)∧
    ∃a raw,actualOldRawCanonical (actualOldCompleteRawMarkWord432 mark++follower)=some (a,raw)

/-- No arbitrary raw canonical word or sign supplied. Both
are the unique actual canonicalization of the same mark and
fixed follower. Old and comparison basis choices remain the
full genuine exterior bases and their three typed lists. -/
def actualOldFirstFiniteRawBranch432
    (mark:ActualOldCompleteRawMark432 D x k)
    (h:actualOldFirstFiniteRawAdmitted432 D R follower mark)
    (A C:Finset (SignedSlot (Slot N.val))):
    ActualOldCompleteMarkedBranch432 (k:=k) D R (x:=x) where
  mark:=mark
  follower:=follower
  followerRead:=followerRead
  ownHit:=h.1
  raw:=Classical.choose (Classical.choose_spec h.2)
  rawSign:=Classical.choose h.2
  canonical:=Classical.choose_spec (Classical.choose_spec h.2)
  oldBasis:=A
  comparisonBasis:=C

/-- Collisions of the literal raw input are algebraic zero;
do not attempt to create a key embedding for them. Missing
an owner does not imply physical zero globally: the actual
component's admission is false; the label belongs where its
true touched owner is selected. -/
theorem actualOldFirstFiniteRawCollision432
    (mark:ActualOldCompleteRawMark432 D x k)
    (h:actualOldRawCanonical (actualOldCompleteRawMarkWord432 mark++follower)=none):
    letters ((actualOldCompleteRawMarkWord432 mark++follower).map axis)=0:=by
  rw [actualOldRawCanonicalExact,h]
  rfl

end
end Step17Source.Occupied.Marked
