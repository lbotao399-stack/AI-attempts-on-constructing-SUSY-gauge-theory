import ActualOccupiedInstructionPieceMarginalReceipts432
import ActualOccupiedInstructionPhysicalAllocation432
import OriginalActualRepairColorSeparated851

/-! The actual grouped instruction restriction laws are nonnegative
and normalized locally: empty=unit, single receives whole normalized
physical piece, split receives product of the actual deleted open
run laws. This is stronger than arbitrary joint factorization with
unknown rescaling between factors. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualRepairColorWord851 XuGap.ActualRepairInstructionOrbit851
open scoped BigOperators
variable {C:Type}[Fintype C][DecidableEq C]
variable {A:Type}[Fintype A][DecidableEq A]

def actualPieceLocalProbability {w:A→ℝ}(r:ActualPieceMarginalReceipt (C:=C) w):Prop:=
  (∀c y,∃v:ℝ,0≤v ∧ r.law c y=(v:ℂ)) ∧
    ∀c,∑y:r.Local c,r.law c y=1

theorem actualEmptyPieceProbability (w:A→ℝ)(hMass:∑x:A,w x=1):
    actualPieceLocalProbability (actualEmptyPieceReceipt w hMass (C:=C)):=by
  constructor
  · intro c y;exact ⟨1,by norm_num,rfl⟩
  · intro c;simp [actualEmptyPieceReceipt]

def actualSingleOwnerLocalEquiv (c0:C):A≃actualSinglePieceLocal (A:=A) c0 c0 where
  toFun a:=⟨some a,by simp⟩
  invFun x:=x.1.get (x.2.mp rfl)
  left_inv a:=rfl
  right_inv x:=by
    apply Subtype.ext
    cases h:x.1 with
    | none=>have hh:=x.2.mp rfl; rw [h] at hh; contradiction
    | some a=>rfl

theorem actualSinglePieceProbability (w:A→ℝ)(hMass:∑x:A,w x=1)
    (hw:∀a,0≤w a)(c0:C):
    actualPieceLocalProbability (actualSinglePieceReceipt w c0):=by
  classical
  constructor
  · intro c y
    change ∃v:ℝ,0≤v ∧ actualSinglePieceLaw w c0 c y=(v:ℂ)
    cases h:y.1 with
    | none=>exact ⟨1,by norm_num,by simp [actualSinglePieceLaw,h]⟩
    | some a=>exact ⟨w a,hw a,by simp [actualSinglePieceLaw,h]⟩
  · intro c
    by_cases hc:c=c0
    · subst c
      change (∑y:actualSinglePieceLocal (A:=A) c0 c0,actualSinglePieceLaw w c0 c0 y)=1
      rw [←show ∑a:A,(w a:ℂ)=1 by exact_mod_cast hMass]
      symm
      apply Fintype.sum_equiv (actualSingleOwnerLocalEquiv c0)
      intro a
      rfl
    · let y0:actualSinglePieceLocal (A:=A) c0 c:=⟨none,by simp [hc]⟩
      have hy:∀y:actualSinglePieceLocal (A:=A) c0 c,y=y0:=by
        intro y
        apply Subtype.ext
        cases h:y.1 with
        | none=>rfl
        | some a=>exact False.elim (hc (y.2.mpr (by simp [h])))
      change (∑y:actualSinglePieceLocal (A:=A) c0 c,actualSinglePieceLaw w c0 c y)=1
      rw [Finset.sum_eq_single y0]
      · rfl
      · intro y _ hne;exact False.elim (hne (hy y))
      · simp

theorem actualSplitCycleProbability {q:ℕ}(hq:0<q)(g:Fin(q+1))
    (t:GapTree q)(p:actualInstructionLeafIndex t→C):
    actualPieceLocalProbability (actualSplitCycleReceipt hq g t p):=by
  classical
  constructor
  · intro c y
    change ∃v:ℝ,0≤v ∧ actualInstructionGroupedLaw t p c y=(v:ℂ)
    refine ⟨∏i:RunFiber t p c,openLaw (actualInstructionLeafLength t i.1) (y i),?_,?_⟩
    · exact Finset.prod_nonneg (fun i _=>by unfold openLaw; positivity)
    · unfold actualInstructionGroupedLaw
      push_cast
      rfl
  · intro c
    change (∑y:RunWord t p c,actualInstructionGroupedLaw t p c y)=1
    unfold actualInstructionGroupedLaw
    rw [←Fintype.prod_sum]
    simp_rw [←Complex.ofReal_sum,openLawMass,Complex.ofReal_one]
    simp

theorem actualAllocatedCycleProbability {q:ℕ}(hq:0<q)(a:ActualCycleAllocation q C):
    actualPieceLocalProbability (actualAllocatedCycleReceipt hq a):=by
  cases a with
  | empty=>exact actualEmptyPieceProbability _ (cycLawMass q hq)
  | single c=>exact actualSinglePieceProbability _ (cycLawMass q hq) (fun w=>by unfold cycLaw; positivity) c
  | split g t p=>exact actualSplitCycleProbability hq g t p

section Physical
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have h:=NeZero.ne n; omega⟩
variable (R:ℕ){G:Type}[Fintype G][Nonempty G][DecidableEq G]
variable (hn:2*R<n)
variable (alloc:∀v:ActualInstructionCycleKey (n:=n) R,
  ActualCycleAllocation (cyclePeriod (n:=n) v.1.val.val-1) C)
variable (markOwner:Site (384*n)→Option C)

/-- Actual physical allocation receipts, not arbitrary abstract
receipt data. All component local piece laws are probabilities. -/
theorem actualAllocatedPhysicalInstructionPieceProbability
    (p:ActualInstructionPiece (n:=n) R):
    actualPieceLocalProbability
      (actualAllocatedInstructionFieldReceipts R hn alloc markOwner (G:=G) p):=by
  classical
  cases p with
  | inl v=>
    -- The actual period cast transports the same cycle law.
    unfold actualAllocatedInstructionFieldReceipts
    have hz:nativeDisplacement (n:=n) v.1.val.val≠0:=
      nativeDisplacementNeZero (n:=n) v.1.val.val R v.1.property v.1.val.property hn
    have hper:2≤cyclePeriod (n:=n) v.1.val.val:=cyclePeriodTwo _ hz
    let q:=cyclePeriod (n:=n) v.1.val.val-1
    have hq:0<q:=by dsimp [q]; omega
    have hp:q+1=cyclePeriod (n:=n) v.1.val.val:=by dsimp [q]; omega
    -- Proof irrelevance identifies actual allocation casts.
    exact hp ▸ actualAllocatedCycleProbability hq (alloc v)
  | inr x=>
    cases he:markOwner x with
    | none=>
      simp only [actualAllocatedInstructionFieldReceipts,he]
      exact actualEmptyPieceProbability _ (actualInstructionPieceMass R hn (.inr x))
    | some c=>
      simp only [actualAllocatedInstructionFieldReceipts,he]
      exact actualSinglePieceProbability _ (actualInstructionPieceMass R hn (.inr x))
        (fun g=>by unfold actualInstructionPieceLaw; positivity) c

/-- Full local instruction tuple, still grouped by original cycle
pieces. No independent color at observed site. -/
abbrev ActualNormalizedLocalInstruction (c:C):=
  ∀p:ActualInstructionPiece (n:=n) R,
    (actualAllocatedInstructionFieldReceipts R hn alloc markOwner (G:=G) p).Local c

def actualNormalizedLocalInstructionWeight (c:C)
    (a:ActualNormalizedLocalInstruction R hn alloc markOwner (G:=G) c):ℂ:=
  ∏p:ActualInstructionPiece (n:=n) R,
    (actualAllocatedInstructionFieldReceipts R hn alloc markOwner (G:=G) p).law c (a p)

theorem actualNormalizedLocalInstructionWeight_real (c:C)
    (a:ActualNormalizedLocalInstruction R hn alloc markOwner (G:=G) c):
    ∃w:ℝ,0≤w ∧ actualNormalizedLocalInstructionWeight R hn alloc markOwner (G:=G) c a=(w:ℂ):=by
  classical
  choose w hw he using fun p:ActualInstructionPiece (n:=n) R=>
    (actualAllocatedPhysicalInstructionPieceProbability R hn alloc markOwner (G:=G) p).1 c (a p)
  refine ⟨∏p,w p,Finset.prod_nonneg (fun p _=>hw p),?_⟩
  unfold actualNormalizedLocalInstructionWeight
  simp_rw [he,Complex.ofReal_prod]

theorem actualNormalizedLocalInstructionMass (c:C):
    ∑a:ActualNormalizedLocalInstruction R hn alloc markOwner (G:=G) c,
      actualNormalizedLocalInstructionWeight R hn alloc markOwner (G:=G) c a=1:=by
  classical
  unfold actualNormalizedLocalInstructionWeight
  rw [←Fintype.prod_sum]
  simp_rw [(actualAllocatedPhysicalInstructionPieceProbability R hn alloc markOwner (G:=G) _).2]
  simp

theorem actualNormalizedLocalInstructionNormMass (c:C):
    ∑a:ActualNormalizedLocalInstruction R hn alloc markOwner (G:=G) c,
      ‖actualNormalizedLocalInstructionWeight R hn alloc markOwner (G:=G) c a‖=1:=by
  have h:=actualNormalizedLocalInstructionMass R hn alloc markOwner (G:=G) c
  have hr:=congrArg Complex.re h
  rw [Complex.sum_re] at hr
  convert hr using 1
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨w,hw,he⟩:=actualNormalizedLocalInstructionWeight_real R hn alloc markOwner (G:=G) c a
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,Complex.ofReal_re]

end Physical
end Step17Source.Occupied.HardTwo
