import GroupedPaths.PathProduct

/-! An absent branch contributes no paths. The canonical coefficients use one zero-length occurrence. Conjugation acts on coefficients and keeps the same support and numerical weights. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {Ω : Type} {α : ℝ}

def Entry.empty (Ω : Type) (α : ℝ) : Entry Ω α where
  Path := Empty
  value _ := Empty.elim
  length := Empty.elim
  bound := Empty.elim
  len := fun p => nomatch p
  nn := fun p => nomatch p
  controls _ := fun p => nomatch p
  finite := (hasSum_fintype _).summable

theorem Entry.empty_read (x : Ω) : (Entry.empty Ω α).read x = 0 := by
  simp [Entry.empty, Entry.read]

theorem Entry.empty_total : (Entry.empty Ω α).total = 0 := by
  simp [Entry.empty, Entry.total]

def Entry.constant (Ω : Type) (α : ℝ) (z : ℂ) : Entry Ω α where
  Path := Unit
  value _ _ := z
  length _ := 0
  bound _ := ‖z‖
  len _ := le_rfl
  nn _ := norm_nonneg _
  controls _ _ := le_rfl
  finite := (hasSum_fintype _).summable

theorem Entry.constant_read (x : Ω) (z : ℂ) : (Entry.constant Ω α z).read x = z := by
  simp [Entry.constant, Entry.read, tsum_fintype]

theorem Entry.constant_total (z : ℂ) : (Entry.constant Ω α z).total = ‖z‖ := by
  simp [Entry.constant, Entry.total, Entry.weight, tsum_fintype]

variable (A : Entry Ω α)

def Entry.conjugate : Entry Ω α where
  Path := A.Path
  value x p := star (A.value x p)
  length := A.length
  bound := A.bound
  len := A.len
  nn := A.nn
  controls x p := (norm_star _).trans_le (A.controls x p)
  finite := A.finite

theorem Entry.conjugate_total : A.conjugate.total = A.total := rfl

theorem Entry.conjugate_read (x : Ω) : A.conjugate.read x = star (A.read x) := by
  exact tsum_star.symm

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Entry.empty
#print axioms XuGap.GroupedPaths.Entry.empty_read
#print axioms XuGap.GroupedPaths.Entry.empty_total
#print axioms XuGap.GroupedPaths.Entry.constant
#print axioms XuGap.GroupedPaths.Entry.constant_read
#print axioms XuGap.GroupedPaths.Entry.constant_total
#print axioms XuGap.GroupedPaths.Entry.conjugate
#print axioms XuGap.GroupedPaths.Entry.conjugate_total
#print axioms XuGap.GroupedPaths.Entry.conjugate_read
