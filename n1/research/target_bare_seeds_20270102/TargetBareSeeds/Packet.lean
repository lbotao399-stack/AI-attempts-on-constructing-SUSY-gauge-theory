import TargetBareSeeds.Tests
import TargetBareSeeds.Control

/-! Ordered expansions use lists with multiplicity. The order of the original word is fixed and each term is an ordinary word. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
variable {V W A B : Type}
abbrev Packet (V W : Type) := List ((W × Test) × List (Term V))

def dataOf (L : W → List (Term V)) (w : Word W) : Packet V W :=
  w.map fun e => (e,L e.1)

def body (q : Packet V W) : Word W := q.map Prod.fst

def prepend (l : Word V) (t : List (Word V)) : List (Word V) :=
  l.flatMap fun x => t.map fun v => x :: v

def expand : Packet V W → List (Word V)
  | [] => [[]]
  | ((_,f),s) :: q => prepend (actions s f) (expand q)

def joinWords (a b : List (Word V)) : List (Word V) :=
  a.flatMap fun u => b.map fun v => u ++ v

theorem body_append (p q : Packet V W) : body (p ++ q) = body p ++ body q := List.map_append

theorem body_data (L : W → List (Term V)) (w : Word W) : body (dataOf L w) = w := by
  simp [body,dataOf,Function.comp_def]

theorem prepend_join (l : Word V) (s t : List (Word V)) :
    prepend l (joinWords s t) = joinWords (prepend l s) t := by
  simp only [prepend,joinWords,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def,List.cons_append]

theorem expand_append (p q : Packet V W) :
    expand (p ++ q) = joinWords (expand p) (expand q) := by
  induction p with
  | nil => simp [expand,joinWords]
  | cons e p ih =>
    obtain ⟨⟨r,f⟩,s⟩ := e
    rw [List.cons_append,expand,ih,expand,prepend_join]

theorem nested_sum (l : List A) (T : A → List B) (F : B → ℂ) :
    ((l.flatMap T).map F).sum = (l.map fun a => ((T a).map F).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem prepend_sum (l : Word V) (s : List (Word V)) (T : Word V → ℂ) :
    ((prepend l s).map T).sum = (l.map fun e => (s.map fun v => T (e :: v)).sum).sum := by
  simp only [prepend,nested_sum,List.map_map,Function.comp_def]

theorem join_sum (s t : List (Word V)) (T : Word V → ℂ) :
    ((joinWords s t).map T).sum =
      (s.map fun u => (t.map fun v => T (u ++ v)).sum).sum := by
  simp only [joinWords,nested_sum,List.map_map,Function.comp_def]

end
end TargetBareSeeds

#print axioms TargetBareSeeds.Packet
#print axioms TargetBareSeeds.dataOf
#print axioms TargetBareSeeds.body
#print axioms TargetBareSeeds.prepend
#print axioms TargetBareSeeds.expand
#print axioms TargetBareSeeds.joinWords
#print axioms TargetBareSeeds.body_append
#print axioms TargetBareSeeds.body_data
#print axioms TargetBareSeeds.prepend_join
#print axioms TargetBareSeeds.expand_append
#print axioms TargetBareSeeds.nested_sum
#print axioms TargetBareSeeds.prepend_sum
#print axioms TargetBareSeeds.join_sum
