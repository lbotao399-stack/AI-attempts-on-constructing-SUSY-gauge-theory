import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Field.Basic

namespace ActualMeasuredForest432

variable {G : Type*} [Group G]

/-- Each occurrence is a genuine oriented old and held fundamental edge. -/
def oldProduct (p : List (G × G)) : G := (p.map Prod.fst).prod
def heldProduct (p : List (G × G)) : G := (p.map Prod.snd).prod

/-- For a fixed transformed path its old terminal rotation, with free root. -/
def terminal (g : G) (p : List (G × G)) : G :=
  (heldProduct p)⁻¹ * g * oldProduct p

theorem terminal_cons_tail (g : G) (p : List (G × G)) (u v : G) :
    terminal g (p ++ [(u,v)]) = v⁻¹ * terminal g p * u := by
  simp [terminal, heldProduct, oldProduct, List.map_append, List.prod_append] <;> group

theorem preserves_held_edge (g : G) (p : List (G × G)) (u v : G) :
    terminal g p * u * (terminal g (p ++ [(u,v)]))⁻¹ = v := by
  rw [terminal_cons_tail]
  group

theorem root_left_at_terminal (g k : G) (p : List (G × G)) :
    terminal (k*g) p =
      ((heldProduct p)⁻¹*k*heldProduct p) * terminal g p := by
  unfold terminal
  group

/-- The terminal value can be moved freely by twisting the chosen root;
    preserves_held_edge remains true for every edge after the same move. -/
theorem realize_terminal_left (g k : G) (p : List (G × G)) :
    terminal ((heldProduct p*k*(heldProduct p)⁻¹)*g) p =
      k * terminal g p := by
  unfold terminal
  group

variable {K : Type*} [Field K] [CharZero K]

/-- In the literal real adjoint color basis the two axis rotations have
    these signs. A vector fixed by both is necessarily zero. -/
theorem one_open_adjoint_zero (v : Fin 3 → K)
    (h0 : ∀ i, v i = if i = 0 then v i else -v i)
    (h1 : ∀ i, v i = if i = 1 then v i else -v i) :
    v = 0 := by
  funext i
  change v i = 0
  have hn : v i = - v i := by
    by_cases hi : i = 0
    · have hj : i ≠ 1 := by
        rw [hi]
        decide
      simpa only [if_neg hj] using h1 i
    · simpa only [if_neg hi] using h0 i
  have hz : (2 : K) * v i = 0 := by
    rw [two_mul]
    calc
      v i + v i = -v i + v i := congrArg (fun x => x + v i) hn
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

#print axioms terminal_cons_tail
#print axioms preserves_held_edge
#print axioms root_left_at_terminal
#print axioms realize_terminal_left
#print axioms one_open_adjoint_zero

end ActualMeasuredForest432
