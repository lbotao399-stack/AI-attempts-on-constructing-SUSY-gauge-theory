import ActualOccupiedInstructionCyclicRotation432

/-! Original one actual instruction field: independent pieces are
complete displacement-cycle words and scaled auxiliary marks, NOT
instruction sites. Reindex the strict physical law exactly into this
piece bank; then use genuine per-piece joint component marginals
(from actual cyclic deletion/whole-cycle/mark law) and finite product
pushforward. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairInstructionOrbit851
  XuGap.ActualRepairColorWord851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have h:=NeZero.ne n;omega⟩
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _

abbrev ActualInstructionCycleKey (R:ℕ):=
  Σ v:RecordDisplacement R, DisplacementCycle (n:=n) v.val.val
abbrev ActualInstructionPiece (R:ℕ):=ActualInstructionCycleKey (n:=n) R⊕Site (384*n)

variable (R:ℕ){G:Type*}[Fintype G][Nonempty G]

def actualInstructionPieceValue (p:ActualInstructionPiece (n:=n) R):Type*:=match p with
  | .inl v=>Words (cyclePeriod (n:=n) v.1.val.val)
  | .inr _=>G
instance (p:ActualInstructionPiece (n:=n) R):Fintype (actualInstructionPieceValue R (G:=G) p):=by
  cases p <;> exact inferInstanceAs (Fintype _)

def actualInstructionPieceLaw (p:ActualInstructionPiece (n:=n) R)
    (x:actualInstructionPieceValue R (G:=G) p):ℝ:=match p with
  | .inl v=>cycLaw (cyclePeriod (n:=n) v.1.val.val) x
  | .inr _=>(Fintype.card G:ℝ)⁻¹

/-- Literal flattening of the original full instruction array: one
proper-color word per true displacement cycle; one independent mark
per actual scaled lattice site. -/
def actualInstructionPieceEquiv:
    (DisplacementFields (n:=n) R×ScaledMarks n G)≃
      (∀p:ActualInstructionPiece (n:=n) R,actualInstructionPieceValue R (G:=G) p) where
  toFun a p:=match p with
    | .inl v=>a.1 v.1 v.2
    | .inr x=>a.2 x
  invFun a:=(fun v c=>a (.inl ⟨v,c⟩),fun x=>a (.inr x))
  left_inv a:=rfl
  right_inv a:=by funext p; cases p <;> rfl

theorem actualInstructionPieceLawExact
    (a:DisplacementFields (n:=n) R×ScaledMarks n G):
    instructionLaw R a=
      ∏p:ActualInstructionPiece (n:=n) R,
        actualInstructionPieceLaw R p (actualInstructionPieceEquiv R a p):=by
  unfold instructionLaw allDisplacementLaw cycleProductLaw scaledMarkLaw
  rw [Fintype.prod_sum_type,Fintype.prod_sigma]
  rfl

theorem actualInstructionPieceMass (hn:2*R<n)
    (p:ActualInstructionPiece (n:=n) R):
    ∑x:actualInstructionPieceValue R (G:=G) p,actualInstructionPieceLaw R p x=1:=by
  cases p with
  | inl v=>
    have hz:nativeDisplacement (n:=n) v.1.val.val≠0:=
      nativeDisplacementNeZero (n:=n) v.1.val.val R v.1.property v.1.val.property hn
    exact actualCyclicMassPositivePeriod _ (cyclePeriodTwo v.1.val.val hz)
  | inr x=>
    change ∑g:G,(Fintype.card G:ℝ)⁻¹=1
    have hc:(Fintype.card G:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul,hc]

section GroupPushforward
variable {C:Type*}[Fintype C][DecidableEq C]
variable (Local:ActualInstructionPiece (n:=n) R→C→Type*)
  [∀p c,Fintype (Local p c)] [∀p c,DecidableEq (Local p c)]
variable (read:∀p,actualInstructionPieceValue R (G:=G) p→∀c,Local p c)
variable (μ:∀p c,Local p c→ℂ)

-- hMarg is supplied by actual cyclic grouped deletion or whole-cycle
-- law, and independent scaled marks, NEVER by arbitrary individual
-- site color weights.
/-- Finite normalized product pushforward of actual complete
displacement-cycle and auxiliary mark piece banks. Each genuine
piece's full joint read marginal is explicitly supplied; grouping
over the actual graph components may then use arbitrary functions
of ALL their instruction restrictions jointly. -/
theorem actualInstructionJointComponentPushforward
    (hMarg:∀p (y:∀c,Local p c),
      (∑x:actualInstructionPieceValue R (G:=G) p,
        (actualInstructionPieceLaw R p x:ℂ)*(if read p x=y then 1 else 0))=
      ∏c:C,μ p c (y c))
    (f:∀c:C,(∀p,Local p c)→ℂ):
    (∑a:DisplacementFields (n:=n) R×ScaledMarks n G,(instructionLaw R a:ℂ)*
      ∏c:C,f c (fun p=>read p (actualInstructionPieceEquiv R a p) c))=
      ∏c:C,∑y:(∀p,Local p c),(∏p,μ p c (y p))*f c y:=by
  classical
  let P:=ActualInstructionPiece (n:=n) R
  let X:=actualInstructionPieceValue R (G:=G)
  let phys:=actualInstructionPieceEquiv R (G:=G)
  let weight:=fun p (x:X p)=>(actualInstructionPieceLaw R p x:ℂ)
  have he:
      (∑a:DisplacementFields (n:=n) R×ScaledMarks n G,(instructionLaw R a:ℂ)*
        ∏c:C,f c (fun p=>read p (phys a p) c))=
      ∑x:(∀p:P,X p),(∏p,weight p (x p))*∏c:C,f c (fun p=>read p (x p) c):=by
    apply Fintype.sum_equiv phys
    intro a
    rw [actualInstructionPieceLawExact R a]
    push_cast
    rfl
  rw [he]
  let Y:=fun p:P=>∀c:C,Local p c
  let F:=fun y:(∀p:P,Y p)=>∏c:C,f c (fun p=>y p c)
  let readAll:=fun x:(∀p:P,X p)=>fun p=>read p (x p)
  have hind:∀x:(∀p:P,X p),∀y:(∀p:P,Y p),
      (∏p,weight p (x p))*(if readAll x=y then 1 else 0)=
      ∏p,weight p (x p)*(if read p (x p)=y p then 1 else 0):=by
    intro x y
    rw [Finset.prod_mul_distrib]
    by_cases h:readAll x=y
    · have hp:∀p,read p (x p)=y p:=congrFun h
      simp [h,hp]
    · have hp:∃p,read p (x p)≠y p:=by
        by_contra! hn
        exact h (funext hn)
      obtain ⟨p,hp⟩:=hp
      have hz:(∏q:P,if read q (x q)=y q then (1:ℂ) else 0)=0:=
        Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
      simp [h,hz]
  have hj:
      (∑x:(∀p:P,X p),(∏p,weight p (x p))*F (readAll x))=
      ∑y:(∀p:P,Y p),(∏p,∏c:C,μ p c (y p c))*F y:=by
    calc
      _=∑x:(∀p:P,X p),∑y:(∀p:P,Y p),
        (∏p,weight p (x p))*(if readAll x=y then 1 else 0)*F y:=by
        apply Finset.sum_congr rfl
        intro x _
        symm
        rw [Finset.sum_eq_single (readAll x)]
        · simp
        · intro y _ hn; simp [hn.symm]
        · simp
      _=∑y:(∀p:P,Y p),(∑x:(∀p:P,X p),
        ∏p,weight p (x p)*(if read p (x p)=y p then 1 else 0))*F y:=by
        rw [Finset.sum_comm]
        simp_rw [hind,Finset.sum_mul]
      _=_:=by
        apply Finset.sum_congr rfl
        intro y _
        rw [←Fintype.prod_sum]
        congr 1
        apply Finset.prod_congr rfl
        intro p _
        exact hMarg p (y p)
  rw [show (∑x:(∀p:P,X p),(∏p,weight p (x p))*∏c:C,f c (fun p=>read p (x p) c))=
    ∑x:(∀p:P,X p),(∏p,weight p (x p))*F (readAll x) by rfl,hj]
  let flip:(∀p:P,Y p)≃(∀c:C,∀p:P,Local p c):=
    {toFun:=fun y c p=>y p c
     invFun:=fun y p c=>y c p
     left_inv:=fun y=>rfl
     right_inv:=fun y=>rfl}
  have hflip:
      (∑y:(∀p:P,Y p),(∏p,∏c:C,μ p c (y p c))*F y)=
      ∑y:(∀c:C,∀p:P,Local p c),∏c:C,(∏p,μ p c (y c p))*f c (y c):=by
    apply Fintype.sum_equiv flip
    intro y
    rw [Finset.prod_mul_distrib]
    rw [Finset.prod_comm]
    rfl
  rw [hflip,←Fintype.prod_sum]

end GroupPushforward
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualInstructionPieceLawExact
#print axioms Step17Source.Occupied.HardTwo.actualInstructionJointComponentPushforward
