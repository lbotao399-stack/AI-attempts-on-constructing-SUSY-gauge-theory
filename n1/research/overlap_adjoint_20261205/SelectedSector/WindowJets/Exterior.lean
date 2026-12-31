import WindowJets.Columns

/-! The shift cancels exactly outside the column window. Inside, the residual and all of its derivatives vanish identically. -/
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
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

variable (h : Family K u t D d ρ m M P U L)

variable (O : NativeWindowRoster G) {v : ℝ} (hv : 0 ≤ v)

theorem exterior (i j : G) (bad : j ∉ O.patch i) :
    actualDefect A O v j i = (A * actualRtilde A O v) j i := by
  rw [actualWindowDefectOutside A O v i j bad,Matrix.add_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.add_apply,Matrix.smul_apply,actualExteriorColumn A O v i j bad,
    smul_zero,add_zero]

def outside (O : NativeWindowRoster G) (L : Matrix G G ℝ) : Matrix G G ℝ :=
  fun j i => if j ∈ O.patch i then 0 else L j i

omit [Fintype G] in
theorem outside_nn (nn : ∀ i j, 0 ≤ A i j) (i j : G) : 0 ≤ outside O A i j := by
  unfold outside
  split
  · exact le_rfl
  exact nn _ _

theorem weighted_exterior (b : Bounds d (2*σ) A P) (hs : 0 ≤ σ)
    {r : ℝ} (margin : ∀ i j, j ∉ O.patch i → r ≤ d j i) :
    Bounds d σ (outside O A) (Real.exp (-σ*r)*P) := by
  have e (j i) : outside O A j i * Real.exp (σ*d j i) ≤
      Real.exp (-σ*r)*(A j i * Real.exp ((2*σ)*d j i)) := by
    unfold outside
    split
    · rw [zero_mul]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (b.nn _ _) (Real.exp_nonneg _))
    next h =>
      rw [mul_left_comm,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_left (margin i j h) hs])) (b.nn _ _)
  refine ⟨outside_nn O b.nn,mul_nonneg (Real.exp_nonneg _) b.cost,?_,?_⟩
  · intro i
    refine (Finset.sum_le_sum (fun j _ => e i j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b.row i) (Real.exp_nonneg _)
  intro j
  refine (Finset.sum_le_sum (fun i _ => e i j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (b.col j) (Real.exp_nonneg _)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.exterior
#print axioms XuGap.WindowJets.outside
#print axioms XuGap.WindowJets.outside_nn
#print axioms XuGap.WindowJets.weighted_exterior
