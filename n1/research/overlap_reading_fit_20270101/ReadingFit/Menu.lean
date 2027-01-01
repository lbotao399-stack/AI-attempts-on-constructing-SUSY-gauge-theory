import ReadingFit.Names
import ReadingFit.Stencil

/-! The full and reduced triangular systems. Scalar extraction takes place separately. Empty field spaces may be used at any absent weight. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def accept (b : Bool) (d n : ℕ) (α : Multi) : Prop :=
  0 < n ∧ n + 2 * mass α ≤ d ∧ (b = true ∨ α ≠ 0 ∨ n < d)

abbrev Menu (b : Bool) (d : ℕ) := {t : ℕ × Multi // accept b d t.1 t.2}

variable {b : Bool} {d : ℕ}
def level (i : Menu b d) := i.val.1
def profile (i : Menu b d) := i.val.2
def rank (i : Menu b d) := level i + 2 * mass (profile i)

theorem valid (i : Menu b d) : 0 < level i ∧ rank i ≤ d := ⟨i.2.1,i.2.2.1⟩

theorem level_le (i : Menu b d) : level i ≤ d :=
  (Nat.le_add_right _ _).trans (valid i).2

theorem reduced (i : Menu false d) : level i < d := by
  obtain ⟨_,k,t⟩ := i.2
  change i.val.1 < d
  rcases t with t|t|t
  · contradiction
  · have := mass_pos t
    omega
  · exact t

theorem same_entry {i j : Menu b d} (e : level i = level j) (k : profile i = profile j) :
    i = j := Subtype.ext (Prod.ext e k)

def code (i : Menu b d) : Fin (d+1) × Grid d :=
  (⟨level i, Nat.lt_succ.mpr (level_le i)⟩,
    fun μ => ⟨profile i μ, by
      have e : profile i μ ≤ mass (profile i) :=
        Finset.single_le_sum (f := profile i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
      have k := (valid i).2
      unfold rank at k
      omega⟩)

instance menuFinite (b : Bool) (d : ℕ) : Fintype (Menu b d) :=
  Fintype.ofInjective code (by
    intro i j h
    exact same_entry (congrArg (fun z => z.1.val) h)
      (funext fun μ => congrArg (fun z => (z.2 μ).val) h))

end ReadingFit

#print axioms ReadingFit.valid
#print axioms ReadingFit.level_le
#print axioms ReadingFit.reduced
#print axioms ReadingFit.same_entry
