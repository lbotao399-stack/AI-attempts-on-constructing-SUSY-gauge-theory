import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.Basic

/-! Full ordered path query dependency, including all link occurrences.
The same actual path reader (no shortest-path replacement) is evaluated
on two held completions agreeing on its literal queries. -/
namespace XuGap.ActualStationaryPathQueryRead948
variable {X S K Q R:Type*} [Monoid R]

def pathQuery (next:X→S→X) (key:X→S→K): X→List S→List K
  | _,[]=>[]
  | x,s::l=>key x s::pathQuery next key (next x s) l

def pathProduct (next:X→S→X) (U:X→S→R): X→List S→R
  | _,[]=>1
  | x,s::l=>U x s*pathProduct next U (next x s) l

theorem path_query_length (next:X→S→X) (key:X→S→K) (x:X) (l:List S):
    (pathQuery next key x l).length=l.length:=by
  induction l generalizing x with
  | nil=>rfl
  | cons s l ih=>simp only [pathQuery,List.length_cons,ih]

theorem path_product_eq (next:X→S→X) (key:X→S→K) (A B:K→Q)
    (U V:X→S→R)
    (hStep:∀ x s,A (key x s)=B (key x s)→U x s=V x s)
    (x:X) (l:List S)
    (h:∀ q∈pathQuery next key x l,A q=B q):
    pathProduct next U x l=pathProduct next V x l:=by
  induction l generalizing x with
  | nil=>rfl
  | cons s l ih=>
    have h0:=hStep x s (h _ (by rw [pathQuery]; exact List.mem_cons_self))
    have h1:∀ q∈pathQuery next key (next x s) l,A q=B q:=by
      intro q hq
      exact h q (by simp only [pathQuery,List.mem_cons];exact Or.inr hq)
    simp only [pathProduct,h0,ih _ h1]

end XuGap.ActualStationaryPathQueryRead948
#print axioms XuGap.ActualStationaryPathQueryRead948.path_query_length
#print axioms XuGap.ActualStationaryPathQueryRead948.path_product_eq

