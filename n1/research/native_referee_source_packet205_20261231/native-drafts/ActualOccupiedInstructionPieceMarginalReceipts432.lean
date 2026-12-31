import ActualOccupiedInstructionAllCycleProduct432

/-! Construct genuine finite joint marginal receipts for original
correlated displacement cycles: empty observed cycle, whole cycle for
one owner, or actual rotated deletion tree for multiple owners.
Independent scaled mark uses its true one physical owner. No product
site color assumption. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualRepairColorWord851 XuGap.ActualRepairInstructionOrbit851
open scoped BigOperators
variable {C:Type}[Fintype C][DecidableEq C]
variable {A:Type}[Fintype A][DecidableEq A]

/-- One complete physical piece joint read law, on true component
fibers. The equality is of the whole retained tuple PMF. -/
structure ActualPieceMarginalReceipt (weight:A→ℝ) where
  Local:C→Type
  finite:∀c,Fintype (Local c)
  equal:∀c,DecidableEq (Local c)
  read:A→∀c,Local c
  law:∀c,Local c→ℂ
  exact:letI : DecidableEq (∀c,Local c):=Classical.decEq _
    ∀y:∀c,Local c,(∑x:A,(weight x:ℂ)*(if read x=y then 1 else 0))=
      ∏c:C,law c (y c)

attribute [instance] ActualPieceMarginalReceipt.finite ActualPieceMarginalReceipt.equal

/-- Product of component exact-read indicators is the whole tuple
indicator. This is elementary finite combinatorics, not separate
law assumptions. -/
theorem actualPieceTupleIndicator {Local:C→Type*}[∀c,DecidableEq (Local c)]
    (x y:∀c,Local c):
    (∏c:C,if x c=y c then (1:ℂ) else 0)=if x=y then 1 else 0:=by
  classical
  by_cases h:x=y
  · subst y; simp
  · have he:∃c,x c≠y c:=by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨c,hc⟩:=he
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

def actualEmptyPieceReceipt (weight:A→ℝ)(hMass:∑x:A,weight x=1):
    ActualPieceMarginalReceipt (C:=C) weight where
  Local:=fun _=>Unit
  finite:=fun _=>inferInstance
  equal:=fun _=>inferInstance
  read:=fun _ _=>()
  law:=fun _ _=>1
  exact:=by
    intro y
    have he:∀x:A,(fun _:C=>())=y:=by intro _;funext c; exact Subsingleton.elim _ _
    simp only [he,if_true,mul_one,Finset.prod_const,one_pow]
    exact_mod_cast hMass

/-- Single owner receives whole original physical piece, including
all cyclic letters if that is what this piece contains. Other groups
have uniquely none, by subtype rather than fictitious zero states. -/
def actualSinglePieceLocal (c0:C)(c:C):Type:=
  {x:Option A // c=c0↔x.isSome}
instance (c0 c:C):Fintype (actualSinglePieceLocal (A:=A) c0 c):=by
  unfold actualSinglePieceLocal
  classical infer_instance
instance (c0 c:C):DecidableEq (actualSinglePieceLocal (A:=A) c0 c):=Classical.decEq _

def actualSinglePieceRead (c0:C)(a:A)(c:C):actualSinglePieceLocal c0 c:=by
  classical
  by_cases h:c=c0
  · exact ⟨some a,by simp [h]⟩
  · exact ⟨none,by simp [h]⟩

def actualSinglePieceLaw (weight:A→ℝ)(c0 c:C)(x:actualSinglePieceLocal c0 c):ℂ:=
  match x.1 with
  | none=>1
  | some a=>(weight a:ℂ)

def actualSinglePieceReceipt (weight:A→ℝ)(c0:C):ActualPieceMarginalReceipt weight where
  Local:=actualSinglePieceLocal (A:=A) c0
  finite:=fun _=>inferInstance
  equal:=fun _=>inferInstance
  read:=actualSinglePieceRead c0
  law:=actualSinglePieceLaw weight c0
  exact:=by
    classical
    intro y
    obtain ⟨a,ha⟩:∃a:A,(y c0).1=some a:=by
      have h:((y c0).1).isSome:=(y c0).2.mp rfl
      cases he:(y c0).1 with
      | none=>simp [he] at h
      | some a=>exact ⟨a,rfl⟩
    have hother:∀c≠c0,(y c).1=none:=by
      intro c hc
      cases he:(y c).1 with
      | none=>rfl
      | some a=>exact False.elim (hc ((y c).2.mpr (by simp [he])))
    have he:∀x:A,actualSinglePieceRead c0 x=y↔x=a:=by
      intro x
      constructor
      · intro h
        have hv:=congrArg Subtype.val (congrFun h c0)
        simpa [actualSinglePieceRead,ha] using hv
      · intro hx
        subst x
        funext c
        apply Subtype.ext
        by_cases hc:c=c0
        · subst c
          simp [actualSinglePieceRead,ha]
        · simp [actualSinglePieceRead,hc,hother c hc]
    calc
      _=(weight a:ℂ):=by
        simp only [he,mul_ite,mul_one,mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      _=_:=by
        symm
        rw [Finset.prod_eq_single c0]
        · simp [actualSinglePieceLaw,ha]
        · intro c _ hc
          simp [actualSinglePieceLaw,hother c hc]
        · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Multiple-owner true cycle: one literal real unobserved cut g,
actual complete GapTree t of remaining word, assigned leaf owners p.
Geometry and no cross-adjacent observations supplied by actual
instruction cut and support theorem, not a chosen independent color
distribution. -/
def actualSplitCycleReceipt {q:ℕ}(hq:0<q)(g:Fin(q+1))
    (t:GapTree q)(p:actualInstructionLeafIndex t→C):
    ActualPieceMarginalReceipt (C:=C) (cycLaw(q+1)) where
  Local:=RunWord t p
  finite:=fun _=>inferInstance
  equal:=fun _=>Classical.decEq _
  read:=fun w c=>fun i=>actualInstructionLeafEquiv t
    (leafRead t (Fin.tail (actualInstructionRotate g.val w))) i.1
  law:=actualInstructionGroupedLaw t p
  exact:=by
    classical
    intro y
    let f:=fun c (x:RunWord t p c)=>if x=y c then (1:ℂ) else 0
    have h:=actualInstructionCyclicGroupedTestRotated hq t p g f
    simp_rw [f,actualPieceTupleIndicator] at h
    -- Each local full tuple sum of its point indicator is the actual
    -- grouped RUN law at that tuple, not pointwise site probability.
    have he:∀c:C,(∑x:RunWord t p c,actualInstructionGroupedLaw t p c x*
      (if x=y c then 1 else 0))=actualInstructionGroupedLaw t p c (y c):=by
      intro c
      simp only [mul_ite,mul_one,mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [he] at h
    exact h

/-- Actual choice of cycle branch from complete observed component
sets. A split stores the literal chosen unobserved position, the
exact remaining cut tree and its actual leaf owner map. No split is
required for one or zero represented components. -/
inductive ActualCycleAllocation (q:ℕ)(C:Type) where
  | empty
  | single (c:C)
  | split (g:Fin(q+1))(t:GapTree q)(owner:actualInstructionLeafIndex t→C)

def actualAllocatedCycleReceipt {q:ℕ}(hq:0<q):
    ActualCycleAllocation q C→ActualPieceMarginalReceipt (C:=C) (cycLaw(q+1))
  | .empty=>actualEmptyPieceReceipt _ (cycLawMass q hq)
  | .single c=>actualSinglePieceReceipt _ c
  | .split g t p=>actualSplitCycleReceipt hq g t p

section PhysicalField
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have h:=NeZero.ne n;omega⟩
variable (R:ℕ){G:Type}[Fintype G][Nonempty G][DecidableEq G]
local instance (p:ActualInstructionPiece (n:=n) R):
    DecidableEq (actualInstructionPieceValue R (G:=G) p):=Classical.decEq _

/-- Full original actual physical instruction piece receipts. Each
actual cycle receipt is selected by its observed component sets (none,
single, or actual gap tree); each mark by its one true owner. All
resulting independent local restrictions preserve their true internal
cycle correlation. -/
abbrev ActualInstructionFieldReceipts:=
  ∀p:ActualInstructionPiece (n:=n) R,
    ActualPieceMarginalReceipt (C:=C) (actualInstructionPieceLaw R (G:=G) p)

/-- Literal physical field receipt construction from one actual
allocation per actual displacement cycle, and one actual owner (or
unused) per auxiliary mark key. The complete support/strict separation
and cut geometry theorems supply those allocations. -/
def actualAllocatedInstructionFieldReceipts (hn:2*R<n)
    (alloc:∀v:ActualInstructionCycleKey (n:=n) R,
      ActualCycleAllocation (cyclePeriod (n:=n) v.1.val.val-1) C)
    (markOwner:Site(384*n)→Option C):
    ActualInstructionFieldReceipts (C:=C)(n:=n) R (G:=G):=by
  classical
  intro p
  cases p with
  | inl v=>
    have hz:nativeDisplacement (n:=n) v.1.val.val≠0:=
      nativeDisplacementNeZero (n:=n) v.1.val.val R v.1.property v.1.val.property hn
    have hper:2≤cyclePeriod (n:=n) v.1.val.val:=cyclePeriodTwo _ hz
    let q:=cyclePeriod (n:=n) v.1.val.val-1
    have hq:0<q:=by dsimp[q];omega
    have he:q+1=cyclePeriod (n:=n) v.1.val.val:=by dsimp[q];omega
    have hrec:ActualPieceMarginalReceipt (C:=C) (cycLaw(cyclePeriod (n:=n) v.1.val.val)):=
      he ▸ actualAllocatedCycleReceipt hq (alloc v)
    exact hrec
  | inr x=>
    cases markOwner x with
    | none=>
      apply actualEmptyPieceReceipt
      exact actualInstructionPieceMass R hn (.inr x)
    | some c=>exact actualSinglePieceReceipt _ c

theorem actualInstructionFieldFromReceipts
    (receipts:ActualInstructionFieldReceipts (C:=C)(n:=n) R (G:=G))
    (f:∀c:C,(∀p:ActualInstructionPiece (n:=n) R,(receipts p).Local c)→ℂ):
    (∑a:DisplacementFields (n:=n) R×ScaledMarks n G,(instructionLaw R a:ℂ)*
      ∏c:C,f c (fun p=>(receipts p).read (actualInstructionPieceEquiv R a p) c))=
      ∏c:C,∑y:(∀p:ActualInstructionPiece (n:=n) R,(receipts p).Local c),
        (∏p,(receipts p).law c (y p))*f c y:=by
  classical
  exact actualInstructionJointComponentPushforward R
    (fun p c=>(receipts p).Local c) (fun p x=>(receipts p).read x)
    (fun p c=>(receipts p).law c) (fun p y=>(receipts p).exact y) f

end PhysicalField
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEmptyPieceReceipt
#print axioms Step17Source.Occupied.HardTwo.actualSinglePieceReceipt
#print axioms Step17Source.Occupied.HardTwo.actualSplitCycleReceipt
