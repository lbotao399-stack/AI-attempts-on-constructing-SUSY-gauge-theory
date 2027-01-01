import LevelFlow.Initial

/-! Extend the individual matches to all derivative components in Short §2. The ratio of profile units is a scalar on each input. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d : ℕ} (A : Start d)

open scoped Classical

def node {i j : Index Unit d} (u : lower i j) : Menu true (field j) :=
  ⟨(field i,diag (jet i-jet j)),pos i,u.2,Or.inl rfl⟩

def Start.insert (r : ℂ) (i j : Index Unit d) : Field (field j) →ₗ[ℂ] Field (field i) :=
  if u : lower i j then
    r ^ order (jet j) • ((LinearMap.proj (node u)).comp
      ((A.e (field j)).comp (takeLabel (field j))))
  else 0

theorem Start.insert_at (r : ℂ) {i j : Index Unit d} (u : lower i j)
    (x : Field (field j)) :
    A.insert r i j x = r ^ order (jet j) • A.e (field j) (takeLabel (field j) x) (node u) := by
  rw [Start.insert,dif_pos u]
  rfl

theorem Start.absent (r : ℂ) {i j : Index Unit d} (u : ¬lower i j) :
    A.insert r i j = 0 := by rw [Start.insert,dif_neg u]

def Start.E (r : ℂ) : Module.End ℂ (Rows Field Unit d) :=
  LinearMap.pi fun i => ∑ j : Index Unit d, (A.insert r i j).comp (LinearMap.proj j)

theorem Start.E_at (r : ℂ) (x : Rows Field Unit d) (i : Index Unit d) :
    A.E r x i = ∑ j, A.insert r i j (x j) := by
  change (∑ j : Index Unit d, (A.insert r i j).comp (LinearMap.proj j)) x = _
  rw [LinearMap.sum_apply]
  rfl

theorem Start.E_supported (r : ℂ) {n : ℕ} {x : Rows Field Unit d} (p : Supported n x) :
    Supported n (A.E r x) := by
  intro i a
  rw [A.E_at]
  apply Finset.sum_eq_zero
  intro j _
  by_cases k : lower i j
  · rw [p j (a.trans_le (total_le k)),map_zero]
  · rw [A.absent r k,LinearMap.zero_apply]

end LevelFlow

#print axioms LevelFlow.Start.insert_at
#print axioms LevelFlow.Start.absent
#print axioms LevelFlow.Start.E_at
#print axioms LevelFlow.Start.E_supported
