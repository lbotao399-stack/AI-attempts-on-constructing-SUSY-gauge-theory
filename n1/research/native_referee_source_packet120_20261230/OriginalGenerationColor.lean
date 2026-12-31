import Mathlib.Data.Fin.Basic

namespace OriginalGenerationColor

def delta (a b : Fin 3) : Int := if a=b then 1 else 0

def eps (a b c : Fin 3) : Int :=
  if a=b || b=c || a=c then 0
  else if (a=0 && b=1 && c=2) || (a=1 && b=2 && c=0) ||
    (a=2 && b=0 && c=1) then 1 else -1

def sum3 (f : Fin 3 → Int) : Int := f 0 + f 1 + f 2

def inner (f g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Int) : Int :=
  sum3 fun a => sum3 fun b => sum3 fun c => sum3 fun d => f a b c d * g a b c d

def sym (a b c d : Fin 3) : Int :=
  delta a b * delta c d + delta a c * delta b d + delta a d * delta b c

def cycle (a b c d : Fin 3) : Int :=
  sum3 fun i => sum3 fun j => sum3 fun k => sum3 fun l =>
    eps a i j * eps b j k * eps c k l * eps d l i

def tree (a b c d : Fin 3) : Int :=
  sum3 fun e => eps a b e * eps c d e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_adjoint_cycle (a b c d : Fin 3) :
    cycle a b c d = delta a b * delta c d + delta a d * delta b c := by
  have h : ∀ a b c d : Fin 3,
      cycle a b c d = delta a b * delta c d + delta a d * delta b c := by decide
  exact h a b c d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_cycle_sym_nonzero : inner cycle sym = 30 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_all_tree_pairings_zero :
    inner tree sym = 0 ∧
    inner (fun a b c d => tree a c b d) sym = 0 ∧
    inner (fun a b c d => tree a d b c) sym = 0 := by decide

set_option maxRecDepth 100000 in
theorem actual_sym_norm : inner sym sym = 45 := by decide

#print axioms actual_adjoint_cycle
#print axioms actual_cycle_sym_nonzero
#print axioms actual_all_tree_pairings_zero
#print axioms actual_sym_norm
end OriginalGenerationColor
