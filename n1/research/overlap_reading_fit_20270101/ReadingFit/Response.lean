import ReadingFit.Profile

/-! The response matrix is built from scaled derivatives of one common column per field weight. The normalization is imposed on unshifted columns only. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {b : Bool} {d : ℕ}
variable (P : ∀ n, X →ₗ[ℂ] V n) (D : Family V X)

def readings (b : Bool) (d : ℕ) : Responses X →ₗ[ℂ] Inputs V b d :=
  LinearMap.pi fun i => (P (level i)).comp (LinearMap.proj (profile i))

def insert (i : Menu b d) : V (level i) →ₗ[ℂ] Responses X :=
  (shift (profile i)).comp (D (level i))

def spanMap (b : Bool) (d : ℕ) : Inputs V b d →ₗ[ℂ] Responses X :=
  ∑ j : Menu b d, (insert D j).comp (LinearMap.proj j)

def matrix (b : Bool) (d : ℕ) : Module.End ℂ (Inputs V b d) :=
  (readings P b d).comp (spanMap D b d)

def entry (i j : Menu b d) := ((LinearMap.proj i).comp (readings P b d)).comp (insert D j)

theorem entry_at (i j : Menu b d) (x : V (level j)) :
    entry P D i j x = P (level i) (shift (profile j) (D (level j) x) (profile i)) := rfl

theorem matrix_sum (x : Inputs V b d) (i : Menu b d) :
    matrix P D b d x i = ∑ j, entry P D i j (x j) := by
  simp only [matrix,spanMap,LinearMap.comp_apply,LinearMap.sum_apply,map_sum,Finset.sum_apply,
    entry,LinearMap.proj_apply]

def Fixed (n : ℕ) : Prop :=
  (∀ x, P n (D n x 0) = x) ∧
  ∀ m, 0 < m → ∀ α, m + 2 * mass α ≤ n →
    (m = n → α ≠ 0) → ∀ x, P m (D n x α) = 0

def OnMenu (b : Bool) (d : ℕ) : Prop := ∀ i : Menu b d, Fixed P D (level i)

end ReadingFit

#print axioms ReadingFit.entry_at
#print axioms ReadingFit.matrix_sum
