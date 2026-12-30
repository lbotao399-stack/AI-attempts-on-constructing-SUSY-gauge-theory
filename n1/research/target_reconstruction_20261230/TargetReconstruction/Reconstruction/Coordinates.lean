import TargetReconstruction.Reconstruction.Nodes

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- The coordinate at index `0` comes from index `3`. -/
@[simp] theorem toOld_0 (x : Space) : toOld x 0 = x 3 := rfl

/-- The coordinate at index `1` comes from index `0`. -/
@[simp] theorem toOld_1 (x : Space) : toOld x 1 = -x 0 := rfl

/-- The coordinate at index `2` comes from index `1`. -/
@[simp] theorem toOld_2 (x : Space) : toOld x 2 = -x 1 := rfl

/-- The coordinate at index `3` comes from index `2`. -/
@[simp] theorem toOld_3 (x : Space) : toOld x 3 = -x 2 := rfl

/-- The coordinate at index `0` comes from index `3`. -/
@[simp] theorem toOldC_0 (x : Fin 4 → ℂ) : toOldC x 0 = x 3 := rfl

/-- The coordinate at index `1` comes from index `0`. -/
@[simp] theorem toOldC_1 (x : Fin 4 → ℂ) : toOldC x 1 = -x 0 := rfl

/-- The coordinate at index `2` comes from index `1`. -/
@[simp] theorem toOldC_2 (x : Fin 4 → ℂ) : toOldC x 2 = -x 1 := rfl

/-- The coordinate at index `3` comes from index `2`. -/
@[simp] theorem toOldC_3 (x : Fin 4 → ℂ) : toOldC x 3 = -x 2 := rfl

/-- The signed permutation preserves volume. -/
theorem toOld_measurePreserving : MeasurePreserving toOld := toOld.measurePreserving

/-- Integrating after the change of variables leaves the integral unchanged. -/
theorem integral_toOld {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E4 → F) :
    (∫ a : Space, g (toOld a)) = ∫ x, g x :=
  toOld_measurePreserving.integral_comp toOld.toHomeomorph.measurableEmbedding g

/-- Pullback evaluates the test function in the original coordinates. -/
theorem pull_apply (f : TargetReconstruction.Test) (x : E4) : pull f x = f (toOld.symm x) := rfl

/-- The two changes of variables cancel on test functions. -/
@[simp] theorem pull_toOld (f : TargetReconstruction.Test) (x : Space) : pull f (toOld x) = f x := by
  rw [pull_apply, toOld.symm_apply_apply]

/-- The Lorentz form has the donors' time-minus-space expression. -/
theorem lorentzForm_toOld (x y : Space) :
    lorentzForm x y = toOld x 0 * toOld y 0 - ∑ k : Fin 3, toOld x k.succ * toOld y k.succ := by
  simp [lorentzForm, metric, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- The quadratic form uses the squared length of the spatial component. -/
theorem lorentzForm_self_toOld (x : Space) :
    lorentzForm x x = (toOld x 0) ^ 2 - spaceSq (toOld x) := by
  simp only [lorentzForm_toOld, spaceSq, sq]

/-- The signed permutation gives the Pauli expansion with the Minkowski metric. -/
theorem mink_toOld (x : Space) :
    mink (toOld x) = ∑ ν, ((metric ν * x ν : ℝ) : ℂ) • sigma ν := by
  simp only [mink, Fin.sum_univ_four, toOld_0, toOld_1, toOld_2, toOld_3, metric]
  simp only [show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, if_true, if_false, neg_one_mul, one_mul]
  rw [add_comm _ (((x 3 : ℝ) : ℂ) • sigma 3)]
  simp only [add_assoc]
  rfl

/-- A row of the Lorentz matrix is the corresponding trace pairing. -/
private theorem lorentz_row (A : GoT.SL2) (x : Space) (μ : Fin 4) :
    metric μ * (Paper.lorentz A *ᵥ x.ofLp) μ =
      ((sigma μ * (A.val * mink (toOld x) * A.valᴴ)).trace / 2).re := by
  rw [mink_toOld]
  simp only [mulVec, dotProduct, Paper.lorentz, of_apply, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    div_ofNat_re, re_sum, Finset.sum_div, Finset.mul_sum, mul_re, ofReal_re, ofReal_im, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro ν _
  unfold metric
  split_ifs <;> ring

/-- The coordinate change intertwines the two actions of the Lorentz group. -/
theorem toOld_lorentz (A : GoT.SL2) (x : Space) :
    toOld (WithLp.toLp 2 (Paper.lorentz A *ᵥ x.ofLp)) = GoT.lorentz A (toOld x) := by
  ext μ
  change _ = ((GoT.pauli μ * (A.val * mink (toOld x) * A.valᴴ)).trace / 2).re
  fin_cases μ
  · simpa [metric, sigma, Paper.pauli, GoT.pauli] using lorentz_row A x 3
  · simpa [metric, sigma, Paper.pauli, GoT.pauli] using lorentz_row A x 0
  · simpa [metric, sigma, Paper.pauli, GoT.pauli] using lorentz_row A x 1
  · simpa [metric, sigma, Paper.pauli, GoT.pauli] using lorentz_row A x 2

end
end TargetReconstruction.Donor

