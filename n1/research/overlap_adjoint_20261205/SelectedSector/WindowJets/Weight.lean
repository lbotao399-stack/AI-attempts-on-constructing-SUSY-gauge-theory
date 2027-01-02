import WindowJets.Majorant
import OriginalActualPhysicalWindowDecay851

/-! Exponential row and column sums for one common nonnegative matrix. The metric is measured on the original full set of fine coordinates. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalPathPower851 ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G : Type} [Fintype G] {A B : Matrix G G ℝ} {P Q ρ σ : ℝ} {d : G → G → ℝ}

structure Bounds (d : G → G → ℝ) (ρ : ℝ) (A : Matrix G G ℝ) (P : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  cost : 0 ≤ P
  row : ∀ i, ∑ j, A i j * Real.exp (ρ*d i j) ≤ P
  col : ∀ j, ∑ i, A i j * Real.exp (ρ*d i j) ≤ P

structure Geometry (d : G → G → ℝ) : Prop where
  diag : ∀ i, d i i = 0
  nn : ∀ i j, 0 ≤ d i j
  symm : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i j ≤ d i k + d k j

theorem Bounds.wrow (a : Bounds d ρ A P) : rowCap (weightAbs d ρ A) P := by
  apply (actualWeightPriceRow _ _ _ _).mp
  simpa only [weightAbs,abs_of_nonneg (a.nn _ _)] using a.row

theorem Bounds.wcol (a : Bounds d ρ A P) : colCap (weightAbs d ρ A) P := by
  apply (actualWeightPriceCol _ _ _ _).mp
  simpa only [weightAbs,abs_of_nonneg (a.nn _ _)] using a.col

theorem Bounds.add (a : Bounds d ρ A P) (b : Bounds d ρ B Q) :
    Bounds d ρ (A+B) (P+Q) := by
  refine ⟨fun i j => add_nonneg (a.nn _ _) (b.nn _ _), add_nonneg a.cost b.cost,?_,?_⟩
  · intro i
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    exact add_le_add (a.row i) (b.row i)
  intro j
  simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  exact add_le_add (a.col j) (b.col j)

theorem Bounds.transpose (a : Bounds d ρ A P) (g : Geometry d) :
    Bounds d ρ Aᵀ P := by
  refine ⟨fun _ _ => a.nn _ _,a.cost,?_,?_⟩
  · intro i
    simp only [Matrix.transpose_apply,g.symm i]
    exact a.col i
  intro j
  simpa only [Matrix.transpose_apply,g.symm j] using a.row j

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Bounds
#print axioms XuGap.WindowJets.Geometry
#print axioms XuGap.WindowJets.Bounds.wrow
#print axioms XuGap.WindowJets.Bounds.wcol
#print axioms XuGap.WindowJets.Bounds.add
#print axioms XuGap.WindowJets.Bounds.transpose
