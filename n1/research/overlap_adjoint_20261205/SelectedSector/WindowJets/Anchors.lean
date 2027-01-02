import WindowJets.Gram

/-! An anchor for each retained row controls the absolute sum at either endpoint of the Gram, before derivatives are summed. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 WickJets
variable {F : Type} [Fintype F] (W : Windows I G) {V : E → Rows G F}
    {J : F → G → ℝ} {a : F → G} {T H N : ℝ}

variable (p : RowsAt K u t D V J T) (b : Prices d ρ a J H N) (g : Geometry d) (hr : 0 ≤ ρ)


omit [DecidableEq G] in
include b in
theorem Prices.point (i : F) (x : G) : 0 ≤ rowWeight d ρ a J i x :=
  mul_nonneg (b.nn _ _) (Real.exp_nonneg _)

omit [DecidableEq G] in
include b g hr in
theorem Prices.path (i : F) (x y : G) :
    J i x * J i y * Real.exp (ρ*d x y) ≤ rowWeight d ρ a J i x * rowWeight d ρ a J i y := by
  have s := g.tri x y (a i)
  rw [g.symm x (a i)] at s
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s hr)
  rw [mul_add,Real.exp_add] at e
  refine (mul_le_mul_of_nonneg_left e (mul_nonneg (b.nn _ _) (b.nn _ _))).trans_eq ?_
  unfold rowWeight
  ring

include b g hr in
theorem Prices.line (x : G) :
    ∑ y, gramWeight J x y * Real.exp (ρ*d x y) ≤ 1+N*H := by
  have diag (y) : (if x = y then 1 else 0) * Real.exp (ρ*d x y) = if x=y then 1 else 0 := by
    by_cases h : x=y <;> simp [h,g.diag]
  simp only [gramWeight,add_mul,diag,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  have l (i) : ∑ y, J i x * J i y * Real.exp (ρ*d x y) ≤ rowWeight d ρ a J i x*H := by
    refine (Finset.sum_le_sum fun y _ => b.path g hr i x y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b.row i) (b.point _ _)
  rw [add_comm]
  refine add_le_add (by simp) ((Finset.sum_le_sum fun i _ => l i).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (b.col x) b.hr

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Prices.point
#print axioms XuGap.WindowJets.Prices.path
#print axioms XuGap.WindowJets.Prices.line
