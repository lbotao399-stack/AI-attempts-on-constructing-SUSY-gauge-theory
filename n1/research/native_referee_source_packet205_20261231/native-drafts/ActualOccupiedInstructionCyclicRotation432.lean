import ActualOccupiedInstructionCutTreeGeometry432
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Exact original normalized cyclic law invariant under actual
rotation to an unobserved physical slot, from strict recursive Crotate.
No uniform proper-color distribution assumption. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualRepairColorWord851
open scoped BigOperators

def actualInstructionRotateOne {q:ℕ}(w:Words (q+1)):Words(q+1):=
  fun i=>w (finRotate (q+1) i)

theorem actualInstructionRotateOneLaw {q:ℕ}(w:Words(q+1)):
    cycLaw (q+1) (actualInstructionRotateOne w)=cycLaw (q+1) w:=by
  have he:actualInstructionRotateOne w=Fin.snoc (Fin.tail w) (w 0):=by
    rw [Fin.snoc_eq_cons_rotate,Fin.cons_self_tail]
    rfl
  have hlist:List.ofFn w=w 0::List.ofFn (Fin.tail w):=by
    rw [List.ofFn_succ]
    rfl
  unfold cycLaw
  rw [he,List.ofFn_succ',hlist,Crotate]

def actualInstructionRotate {q:ℕ}:ℕ→Words(q+1)→Words(q+1)
  | 0,w=>w
  | k+1,w=>actualInstructionRotateOne (actualInstructionRotate k w)

theorem actualInstructionRotateLaw {q:ℕ}(k:ℕ)(w:Words(q+1)):
    cycLaw(q+1)(actualInstructionRotate k w)=cycLaw(q+1) w:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [actualInstructionRotate,actualInstructionRotateOneLaw,ih]

/-- Position arithmetic on the actual cyclic lattice word: iteration
by k sends rotated position 0 to exactly the original slot k modulo
the true displacement cycle period. -/
theorem actualInstructionRotate_at {q:ℕ}(k:ℕ)(w:Words(q+1))(i:Fin(q+1)):
    actualInstructionRotate k w i=w (i+(k:Fin(q+1))):=by
  induction k generalizing i with
  | zero=>simp [actualInstructionRotate]
  | succ k ih=>
    rw [actualInstructionRotate,actualInstructionRotateOne,ih,finRotate_apply]
    congr 1
    rw [Nat.cast_succ]
    ac_rfl

/-- Rotate to the actual selected unobserved slot g. All observations
elsewhere move by the same cyclic permutation. -/
theorem actualInstructionRotate_first {q:ℕ}(w:Words(q+1))(g:Fin(q+1)):
    actualInstructionRotate g.val w 0=w g:=by
  rw [actualInstructionRotate_at,zero_add]
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt g.isLt])

/-- Actual rotation is a bijection of the whole cyclic word bank,
not resampling after selecting a physical gap. -/
def actualInstructionRotationEquiv (q k:ℕ):Words (q+1)≃Words(q+1) where
  toFun:=actualInstructionRotate k
  invFun:=fun w i=>w (i-(k:Fin(q+1)))
  left_inv:=by
    intro w
    funext i
    rw [actualInstructionRotate_at,sub_add_cancel]
  right_inv:=by
    intro w
    funext i
    rw [actualInstructionRotate_at]
    simp

/-- Arbitrary complete grouped retained-leaf tests after a literal
cyclic cut at g. Exact change of variables uses same cyclic word
law and its proven rotation invariance. -/
theorem actualInstructionCyclicGroupedTestRotated {q:ℕ}(hq:0<q)
    {C:Type*}[Fintype C][DecidableEq C]
    (t:GapTree q)(p:actualInstructionLeafIndex t→C)(g:Fin(q+1))
    (f:∀c:C,RunWord t p c→ℂ):
    (∑w:Words(q+1),(cycLaw(q+1) w:ℂ)*
      ∏c:C,f c (fun i=>actualInstructionLeafEquiv t
        (leafRead t (Fin.tail (actualInstructionRotate g.val w))) i.1))=
      ∏c:C,∑x:RunWord t p c,actualInstructionGroupedLaw t p c x*f c x:=by
  calc
    _=∑w:Words(q+1),(cycLaw(q+1) w:ℂ)*
      ∏c:C,f c (fun i=>actualInstructionLeafEquiv t (leafRead t (Fin.tail w)) i.1):=by
      apply Fintype.sum_equiv (actualInstructionRotationEquiv q g.val)
      intro w
      change (cycLaw(q+1) w:ℂ)*_=(cycLaw(q+1)(actualInstructionRotate g.val w):ℂ)*_
      rw [actualInstructionRotateLaw]
    _= _:=actualInstructionCyclicGroupedTest t p hq f

/-- Zero represented components: the full actual cyclic law has unit
mass. Exactly one represented owner uses that entire normalized law
and no invented cut. -/
theorem actualInstructionWholeCycleUnit {q:ℕ}(hq:0<q):
    (∑w:Words(q+1),(cycLaw(q+1) w:ℂ))=1:=by
  exact_mod_cast (cycLawMass q hq)

theorem actualInstructionWholeCycleSingleOwner {q:ℕ}(hq:0<q)(f:Words(q+1)→ℂ)
    (g:ℂ):
    ∑w:Words(q+1),(cycLaw(q+1) w:ℂ)*(g*f w)
      =g*(∑w:Words(q+1),(cycLaw(q+1) w:ℂ)*f w):=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualInstructionRotateOneLaw
#print axioms Step17Source.Occupied.HardTwo.actualInstructionRotateLaw
#print axioms Step17Source.Occupied.HardTwo.actualInstructionRotate_first
