import ActualOldNativeRatioQuadraticPrice432
import Mathlib.Data.Fin.Tuple.Basic
/-! Exact grouping of the ORIGINAL scalar-color ordered ratio chain
by its physical stored-link itinerary. Every intermediate color is
summed over the actual finite color roster, including repeats. This
is the algebraic color-block receiver for the authentic native
Pulse.Itinerary.combo / Coat.circle; it does not identify the old
one-grid geometry with any doubled target or change selected matrices. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix
noncomputable section
variable {B C:Type}[Fintype B][DecidableEq B][Fintype C][DecidableEq C]

def actualOldNativeRatioColorBlock432(A:Matrix (B×C) (B×C) ℝ)(i j:B):Matrix C C ℝ:=
  A.submatrix (Prod.mk i) (Prod.mk j)

def actualOldNativeRatioColorBlockChain432(A E:Matrix (B×C) (B×C) ℝ)(i j:B):List B→Matrix C C ℝ
  | []=>actualOldNativeRatioColorBlock432 A i j
  | x::xs=>actualOldNativeRatioColorBlock432 (-E) i x * actualOldNativeRatioColorBlockChain432 A E x j xs

theorem actualOldNativeRatioColorBlockChainRead432(A E:Matrix (B×C) (B×C) ℝ)
    (n:ℕ)(p:Fin n→B)(i j:B)(a b:C):
    (∑c:Fin n→C,actualRatioChain A E (i,a) (j,b) (List.ofFn (fun q=>(p q,c q))))=
      actualOldNativeRatioColorBlockChain432 A E i j (List.ofFn p) a b:=by
  induction n generalizing i a with
  | zero=>simp [actualRatioChain,actualOldNativeRatioColorBlockChain432,actualOldNativeRatioColorBlock432,List.ofFn_zero]
  | succ n ih=>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>C)),Fintype.sum_prod_type]
    rw [List.ofFn_succ,actualOldNativeRatioColorBlockChain432,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    calc
      _=∑q:Fin n→C,(-E (i,a) (p 0,x))*actualRatioChain A E (p 0,x) (j,b)
          (List.ofFn (fun t=>(p t.succ,q t))):=by
        apply Finset.sum_congr rfl
        intro q _
        change actualRatioChain A E (i,a) (j,b) (List.ofFn (fun t=>(p t,Fin.cons (α:=fun _:Fin (n+1)=>C) x q t)))=_
        simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,actualRatioChain]
      _=_:=by
        rw [←Finset.mul_sum,ih (fun t=>p t.succ) (p 0) x]
        rfl

/-- Endpoint color contraction gives exactly the link-level quadratic
letter when the scalar old endpoint field is the same full tangent z.
The n+1 E factors and one final A block are kept, not color traces
chosen independently at each hop. -/
theorem actualOldNativeRatioColorBlockLetter432(A E:Matrix (B×C) (B×C) ℝ)
    (z:B×C→ℝ)(n:ℕ)(p:Fin (n+1)→B)(i j:B):
    (1/2:ℝ)*∑a:C,∑b:C,∑c:Fin (n+1)→C,
      z (i,a)*actualRatioChain A E (i,a) (j,b) (List.ofFn (fun q=>(p q,c q)))*z (j,b)=
    (1/2:ℝ)*∑a:C,z (i,a)*∑b:C,actualOldNativeRatioColorBlockChain432 A E i j (List.ofFn p) a b*z (j,b):=by
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.sum_mul,←Finset.mul_sum,actualOldNativeRatioColorBlockChainRead432] <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioColorBlockChainRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioColorBlockLetter432
