import LevelFlow.Aligned

/-! Columns with one position are exactly the full reading menu. This conversion keeps the actual derivative index. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {Q : ∀ n, Module.End ℂ (V n)}
variable {ι : Type} [Fintype ι] {d : ℕ}

def input (i : Index Unit d) : Menu true d :=
  ⟨(field i,jet i ()),pos i,by
    have e := bound i
    simpa [total,order] using e,Or.inl rfl⟩

def output (i : Menu true d) : Index Unit d :=
  ⟨(level i,fun _ => profile i),(valid i).1,by
    simpa [order,rank] using (valid i).2⟩

theorem to_menu (i : Menu true d) : input (output i) = i := rfl

theorem from_menu (i : Index Unit d) : output (input i) = i := rfl

def asRows (d : ℕ) : Inputs V true d ≃ₗ[ℂ] Rows V Unit d where
  toFun x i := x (input i)
  invFun x i := x (output i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_at (x : Inputs V true d) (i : Index Unit d) :
    asRows d x i = x (input i) := rfl

theorem one_site (i j : Index Unit d) : lower i j ↔
    jet j () ≤ jet i () ∧ field i + 2 * mass (jet i () - jet j ()) ≤ field j := by
  have e : jet j ≤ jet i ↔ jet j () ≤ jet i () :=
    ⟨fun h => h (),fun h _ => h⟩
  simp only [lower,diag,e,Fintype.sum_unique,Pi.sub_apply]

end LevelFlow

#print axioms LevelFlow.to_menu
#print axioms LevelFlow.from_menu
#print axioms LevelFlow.read_at
#print axioms LevelFlow.one_site
