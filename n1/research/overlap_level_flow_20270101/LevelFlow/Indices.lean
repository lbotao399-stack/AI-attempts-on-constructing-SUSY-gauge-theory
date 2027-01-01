import LevelFlow.Positions

/-! An arbitrary finite set of profile positions. The ordinary field coordinate at zero weight has already been removed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

abbrev Index (ι : Type) [Fintype ι] (d : ℕ) :=
  {z : ℕ × Powers ι // 0 < z.1 ∧ z.1 + 2 * order z.2 ≤ d}

variable {ι : Type} [Fintype ι] {d : ℕ}

def field (i : Index ι d) := i.val.1
def jet (i : Index ι d) := i.val.2
def total (i : Index ι d) := field i + 2 * order (jet i)

theorem pos (i : Index ι d) : 0 < field i := i.2.1
theorem bound (i : Index ι d) : total i ≤ d := i.2.2
theorem small (i : Index ι d) : field i ≤ d :=
  (Nat.le_add_right _ _).trans (bound i)

theorem same {i j : Index ι d} (h : field i = field j) (e : jet i = jet j) : i = j :=
  Subtype.ext (Prod.ext h e)

def indexCode (i : Index ι d) : Fin (d+1) × (ι → Grid d) :=
  (⟨field i,Nat.lt_succ.mpr (small i)⟩, fun t μ => ⟨jet i t μ, by
    have a : jet i t μ ≤ mass (jet i t) :=
      Finset.single_le_sum (f := jet i t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
    have c : mass (jet i t) ≤ order (jet i) :=
      Finset.single_le_sum (f := fun k => mass (jet i k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have e := bound i
    unfold total at e
    omega⟩)

open scoped Classical

instance indexFinite (ι : Type) [Fintype ι] (d : ℕ) : Fintype (Index ι d) :=
  Fintype.ofInjective indexCode (by
    intro i j e
    exact same (congrArg (fun z => z.1.val) e)
      (funext fun t => funext fun μ => congrArg (fun z => (z.2 t μ).val) e))

abbrev Rows (V : ℕ → Type) (ι : Type) [Fintype ι] (d : ℕ) :=
  (i : Index ι d) → V (field i)

end LevelFlow

#print axioms LevelFlow.pos
#print axioms LevelFlow.bound
#print axioms LevelFlow.small
#print axioms LevelFlow.same
