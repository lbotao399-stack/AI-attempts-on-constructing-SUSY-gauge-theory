import GroupedPaths.SolvedColumn

/-! Taking a literal component row preserves each direction of the path bound. A direct end may have different bounds at its fine and coarse roots. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ} [Fintype l] [Fintype m] [Fintype n]
    {a b : ℝ}

def Paths.upper (A : Paths Ω α (l ⊕ m) n) : Paths Ω α l n :=
  ⟨fun i j => A.get (.inl i) j⟩
def Paths.lower (A : Paths Ω α (l ⊕ m) n) : Paths Ω α m n :=
  ⟨fun i j => A.get (.inr i) j⟩

theorem Paths.split_both {A : Paths Ω α (l ⊕ m) n} (h : A.both a) :
    A.upper.both a ∧ A.lower.both a := by
  have split (j : n) : A.upper.transpose.row j + A.lower.transpose.row j ≤ a := by
    have z := h.2 j
    rw [Paths.row, Fintype.sum_sum_type] at z
    exact z
  exact ⟨⟨fun i => h.1 (.inl i), fun j =>
    (le_add_of_nonneg_right (A.lower.transpose.row_nn j)).trans (split j)⟩,
    ⟨fun i => h.1 (.inr i), fun j =>
    (le_add_of_nonneg_left (A.upper.transpose.row_nn j)).trans (split j)⟩⟩

theorem Admits.split {V : Ω → Matrix (l ⊕ m) n ℂ} (h : Admits α V a) :
    Admits α (fun x => (V x).toRows₁) a ∧ Admits α (fun x => (V x).toRows₂) a := by
  obtain ⟨A,p,u⟩ := h
  have k := Paths.split_both p
  exact ⟨⟨A.upper, k.1, fun x => congrArg Matrix.toRows₁ (u x)⟩,
    ⟨A.lower, k.2, fun x => congrArg Matrix.toRows₂ (u x)⟩⟩

def Directional (α : ℝ) (V : Ω → Matrix m n ℂ) (a b : ℝ) : Prop :=
  ∃ A : Paths Ω α m n, A.cap a ∧ A.transpose.cap b ∧ ∀ x, A.read x = V x

theorem Directional.correct {V W : Ω → Matrix m n ℂ} {d : ℝ} (lead : Directional α W a b)
    (err : Admits α (fun x => V x - W x) d) (ha : 0 ≤ α) :
    Directional α V (a+d) (b+d) := by
  obtain ⟨A,o,p,e⟩ := lead
  obtain ⟨B,f,g⟩ := err
  refine ⟨A.add B, fun i => ?_, fun j => ?_, fun x => ?_⟩
  · simp only [Paths.row, Paths.add_price, Matrix.add_apply, Finset.sum_add_distrib]
    exact add_le_add (o i) (f.1 i)
  · simp only [Paths.row, Paths.transpose_price, Paths.add_price, Matrix.transpose_apply,
      Matrix.add_apply, Finset.sum_add_distrib]
    exact add_le_add (p j) (f.2 j)
  · rw [Paths.add_read _ _ ha, e, g, add_sub_cancel]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.upper
#print axioms XuGap.GroupedPaths.Paths.lower
#print axioms XuGap.GroupedPaths.Paths.split_both
#print axioms XuGap.GroupedPaths.Admits.split
#print axioms XuGap.GroupedPaths.Directional
#print axioms XuGap.GroupedPaths.Directional.correct
