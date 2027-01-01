import ReadingFit.Grid

/-! The transpose of the finite cube evaluation has an explicit right inverse on every fixed order, with no condition on moments above it. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

abbrev Weights (d : ℕ) := Grid d → Spin → ℂ

def stencil (d : ℕ) (x : Atom → ℂ) : Weights d :=
  fun y j => ∑ a : Grid d, x (powers a,j,0) * dualGrid a y

def moment {d : ℕ} (f : Weights d) (b : Multi) (j : Spin) :=
  ∑ y : Grid d, f y j * gridPower b y

theorem stencil_rep {d : ℕ} (x : Atom → ℂ) (b : Grid d) (j : Spin) :
    moment (stencil d x) (powers b) j = x (powers b,j,0) := by
  unfold moment stencil
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,dual_grid]
  simp

theorem lower_cube {d : ℕ} (b : Multi) (e : mass b ≤ d) :
    ∃ a : Grid d, powers a = b := by
  have k (μ : Fin 4) : b μ < d+1 := Nat.lt_succ.mpr
    ((Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)).trans e)
  exact ⟨fun μ => ⟨b μ,k μ⟩,rfl⟩

theorem stencil_deg {d : ℕ} (x : Atom → ℂ) (b : Multi) (j : Spin) (e : mass b ≤ d) :
    moment (stencil d x) b j = x (b,j,0) := by
  obtain ⟨a,rfl⟩ := lower_cube b e
  exact stencil_rep x a j

end ReadingFit

#print axioms ReadingFit.stencil_rep
#print axioms ReadingFit.lower_cube
#print axioms ReadingFit.stencil_deg
