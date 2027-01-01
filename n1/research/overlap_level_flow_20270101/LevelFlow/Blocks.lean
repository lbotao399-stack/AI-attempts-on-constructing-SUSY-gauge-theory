import LevelFlow.Computed
import LevelFlow.Descent
import LevelFlow.Divided

/-! The field part of (6), before applying the column factor for the incoming derivative. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

variable (T : Tests X V) (B : Family V X) {s : ℕ}
variable {ι : Type} [Fintype ι] {d : ℕ}

open scoped Classical

def edge (i j : Index ι d) : V (field j) →ₗ[ℂ] V (field i) :=
  if e : j = i then e ▸ mainBlock T B j.val.1
  else if k : lower i j then
    count (jet i - jet j) • ((LinearMap.proj (residual k (Ne.symm e))).comp (restBlock T B (field j)))
  else 0

theorem pivot (i : Index ι d) : edge T B i i = mainBlock T B (field i) := by
  rw [edge,dif_pos rfl]
  rfl

theorem below {i j : Index ι d} (e : i ≠ j) (k : lower i j) (v : V (field j)) :
    edge T B i j v = count (jet i - jet j) • restBlock T B (field j) v (residual k e) := by
  rw [edge,dif_neg e.symm,dif_pos k]
  rfl

theorem outside {i j : Index ι d} (h : ¬lower i j) : edge T B i j = 0 := by
  have e : j ≠ i := fun t => h (t ▸ self_lower j)
  rw [edge,dif_neg e,dif_neg h]

theorem spin_edge (h : T.works B s) (g : T.symmetry B s) (a : d ≤ s)
    (i j : Index ι d) (x : V (field j)) :
    edge T B i j (T.spin (field j) x) = T.spin (field i) (edge T B i j x) := by
  by_cases e : i = j
  · subst j
    rw [pivot]
    exact main_spin T B h g (pos i) ((small i).trans a) x
  by_cases k : lower i j
  · rw [below T B e k,below T B e k,map_smul,
      rest_spin T B h g (pos j) ((small j).trans a)]
    rfl
  · rw [outside T B k,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

end LevelFlow

#print axioms LevelFlow.pivot
#print axioms LevelFlow.below
#print axioms LevelFlow.outside
#print axioms LevelFlow.spin_edge
