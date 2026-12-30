import WkOrderClaim

/-!
# Invariance of simultaneous graph convergence under a fixed local operator
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem graph_field (c : VacuumBalance.Core T) (V : T.L) (h : Test)
    {x : ℕ → T.U.smooth} (a : GraphNull T x) :
    GraphNull T (fun n => T.field V h (x n)) := by
  obtain ⟨N,b⟩ := c.field_bound V
  intro k
  obtain ⟨C,s,e⟩ := b k
  have t := (a (k+N)).const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h)
  rw [mul_zero] at t
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => e h (x n)) t

theorem graph_add {x y : ℕ → T.U.smooth} (a : GraphNull T x) (b : GraphNull T y) :
    GraphNull T (fun n => x n + y n) := by
  intro k
  have t := (a k).add (b k)
  rw [add_zero] at t
  simp only [map_add,Submodule.coe_add]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) t

theorem graph_scale {x : ℕ → T.U.smooth} (a : GraphNull T x) (c : ℂ) :
    GraphNull T (fun n => c • x n) := by
  intro k
  have t := (a k).const_mul ‖c‖
  rw [mul_zero] at t
  simpa only [map_smul,Submodule.coe_smul_of_tower,norm_smul] using t

#print axioms WeakWard.graph_field
#print axioms WeakWard.graph_add
#print axioms WeakWard.graph_scale
end WeakWard
