import WindowJets.Weight

/-! The cost of matrix multiplication is the product of the two weighted sums. The inverse cost is a scalar recursion through the chosen derivative order. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalPathPower851 ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G : Type} [Fintype G] {A B : Matrix G G ℝ} {P Q ρ σ : ℝ} {d : G → G → ℝ}

theorem Bounds.mul (a : Bounds d ρ A P) (b : Bounds d ρ B Q) (g : Geometry d) (h : 0 ≤ ρ) :
    Bounds d ρ (A*B) (P*Q) := by
  let T := weightAbs d ρ A * weightAbs d ρ B
  have e (i j) : (A*B) i j * Real.exp (ρ*d i j) ≤ |T i j| := by
    have r := (actualWeightedMultiply d ρ h g.tri A B i j).trans (le_abs_self _)
    simpa only [weightAbs,abs_of_nonneg (mul_nn a.nn b.nn _ _)] using r
  refine ⟨mul_nn a.nn b.nn,mul_nonneg a.cost b.cost,?_,?_⟩
  · intro i
    exact (Finset.sum_le_sum fun j _ => e i j).trans
      (actualAbsRowMul _ _ P Q a.cost b.cost a.wrow b.wrow i)
  intro j
  exact (Finset.sum_le_sum fun i _ => e i j).trans
    (actualAbsColMul _ _ P Q a.cost b.cost a.wcol b.wcol j)

theorem Bounds.shrink (a : Bounds d ρ A P) (g : Geometry d) (h : σ ≤ ρ) :
    Bounds d σ A P := by
  have e (i j) := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (g.nn i j))) (a.nn i j)
  exact ⟨a.nn,a.cost,fun i => (Finset.sum_le_sum fun j _ => e i j).trans (a.row i),
    fun j => (Finset.sum_le_sum fun i _ => e i j).trans (a.col j)⟩

def amount (P Q : ℝ) : ℕ → ℝ
  | 0 => P
  | k+1 => P + P*(Q * amount P Q k)

theorem Bounds.envelope (a : Bounds d ρ A P) (b : Bounds d ρ B Q) (g : Geometry d)
    (h : 0 ≤ ρ) (k : ℕ) : Bounds d ρ (WindowJets.envelope A B k) (amount P Q k) := by
  induction k with
  | zero => exact a
  | succ k ih => exact a.add (a.mul (b.mul ih g h) g h)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Bounds.mul
#print axioms XuGap.WindowJets.Bounds.shrink
#print axioms XuGap.WindowJets.amount
#print axioms XuGap.WindowJets.Bounds.envelope
