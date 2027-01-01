import ActualStationaryLaurentDivisionRoster432
import Mathlib.Data.Finset.Order

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Actual exterior coefficient tensor on one numbered physical
momentum group; other momentum groups remain in the exponent roster.
Additional passive color/slot args can be fixed pointwise. -/
abbrev ActualPhysicalLaurentExterior432 (k:ℕ) :=
  ActualStationaryLaurentExponent432 k→Finset (Fin 4)→ℝ

/-- True contraction by q_j=z_{g,j}−1 on sorted exterior basis.
At coefficient level multiplication by z_{g,j} shifts the
integral exponent exactly one; no finite torus reduction. -/
def actualPhysicalLaurentContract432 {k:ℕ}(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k):ActualPhysicalLaurentExterior432 k:=
  fun n S=>∑ j∈Finset.univ.filter (fun j:Fin 4=>j∉S),
    (-1:ℝ)^((S.filter (fun i=>i<j)).card)*
      (C (Function.update n (g,j) (n (g,j)-1)) (insert j S)-C n (insert j S))

/-- Explicit genuine lift key for the original physical four-axis
recursion: source exterior lies entirely below struck axis j;
same actual monomial and each numbered signed partial coordinate. -/
abbrev ActualPhysicalLaurentLiftKey432 (k:ℕ)(g:Fin k):=
  Σ j:Fin 4, ({S:Finset (Fin 4)//∀i∈S,i<j}×
    ActualStationaryLaurentDivisionKey432 k (g,j))

def actualPhysicalLaurentLiftExponent432 {k:ℕ}(g:Fin k)
    (p:ActualPhysicalLaurentLiftKey432 k g):ActualStationaryLaurentExponent432 k:=
  fun r=>if r.1=g ∧ p.1<r.2 then 0
    else actualStationaryLaurentDivExponent432 (g,p.1) p.2.2 r

def actualPhysicalLaurentLiftExterior432 {k:ℕ}(g:Fin k)
    (p:ActualPhysicalLaurentLiftKey432 k g):Finset (Fin 4):=
  insert p.1 p.2.1.val

def actualPhysicalLaurentLiftValue432 {k:ℕ}(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k)
    (p:ActualPhysicalLaurentLiftKey432 k g):ℝ:=
  (-1:ℝ)^p.2.1.val.card*
    actualStationaryLaurentDivisionSign432 (p.2.2.1 (g,p.1))*
      C p.2.2.1 p.2.1.val

/-- This pre-sum constructor is exactly
Σ_j e_j∧Div_j P_<j Eval_>j u from original Lemma 8.3,
with physical max-axis exterior insertion and canonical
integral exponent reset, before signed coefficient grouping.
Contraction exactness needs actual closure and absolute
Laurent summability; neither is inferred by definition. -/
def actualPhysicalLaurentLift432 {k:ℕ}(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k):ActualPhysicalLaurentExterior432 k:=
  fun n S=>∑' p:ActualPhysicalLaurentLiftKey432 k g,
    if actualPhysicalLaurentLiftExponent432 g p=n ∧
       actualPhysicalLaurentLiftExterior432 g p=S then
      actualPhysicalLaurentLiftValue432 g C p else 0

/-- True max-axis insertion changes one exterior degree,
and retains every member of the actual source oriented basis. -/
theorem actualPhysicalLaurentLiftExteriorCard432 {k:ℕ}(g:Fin k)
    (p:ActualPhysicalLaurentLiftKey432 k g):
    (actualPhysicalLaurentLiftExterior432 g p).card=p.2.1.val.card+1:=by
  have h:p.1∉p.2.1.val:=fun hm=>
    (lt_irrefl p.1) (p.2.1.property p.1 hm)
  exact Finset.card_insert_of_notMem h

/-- The same independent momentum group has future axes
evaluated at one; other groups are not discarded. -/
theorem actualPhysicalLaurentLiftFutureZero432 {k:ℕ}(g:Fin k)
    (p:ActualPhysicalLaurentLiftKey432 k g)(r:Fin 4)(h:p.1<r):
    actualPhysicalLaurentLiftExponent432 g p (g,r)=0:=by
  simp [actualPhysicalLaurentLiftExponent432,h]

theorem actualPhysicalLaurentLiftOtherGroup432 {k:ℕ}(g g':Fin k)
    (h:g'≠g)(p:ActualPhysicalLaurentLiftKey432 k g)(r:Fin 4):
    actualPhysicalLaurentLiftExponent432 g p (g',r)=p.2.2.1 (g',r):=by
  have hn:(g',r)≠(g,p.1):=fun e=>h (congrArg Prod.fst e)
  simp [actualPhysicalLaurentLiftExponent432,h,actualStationaryLaurentDivOther432 _ _ hn]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalLaurentLiftExteriorCard432
#print axioms Step17Source.Occupied.Marked.actualPhysicalLaurentLiftFutureZero432
#print axioms Step17Source.Occupied.Marked.actualPhysicalLaurentLiftOtherGroup432
