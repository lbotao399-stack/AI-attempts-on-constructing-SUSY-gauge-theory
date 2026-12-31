import HeldChart.Affine

/-! The chosen ordering of the Lie coordinates cancels by conjugation. The derivative of the simultaneous substitution has one block per physical edge. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {J ι : Type} [Fintype J] [Fintype ι] (coord : J × Fin 3 ≃ ι)

def blocks : (ι → ℝ) ≃L[ℝ] (J → Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z i k := z (coord (i,k))
    invFun x j := x (coord.symm j).1 (coord.symm j).2
    left_inv z := by funext j; simp
    right_inv x := by funext i k; simp
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

omit [Fintype J] in
theorem block_apply (z : ι → ℝ) (i : J) (k : Fin 3) :
    blocks coord z i k = z (coord (i,k)) := rfl

def change (f : J → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : ι → ℝ) :=
  (blocks coord).symm (fun i => f i (blocks coord z i))

omit [Fintype J] in
theorem change_apply (f : J → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : ι → ℝ) (i : J) :
    blocks coord (change coord f z) i = f i (blocks coord z i) := by
  rw [change,ContinuousLinearEquiv.apply_symm_apply]

variable (f : J → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : ι → ℝ)
    (d : J → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (h : ∀ i, HasFDerivAt (f i) (d i) (blocks coord z i))

include h in
theorem block_diff :
    HasFDerivAt (change coord f)
      ((blocks coord).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.piMap d).comp (blocks coord).toContinuousLinearMap)) z := by
  have k : HasFDerivAt (fun x : J → Fin 3 → ℝ => fun i => f i (x i))
      (ContinuousLinearMap.piMap d) (blocks coord z) := by
    apply hasFDerivAt_pi'.mpr
    intro i
    let p : (J → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
    have w : HasFDerivAt (f i) (d i) (p (blocks coord z)) := h i
    exact w.comp (blocks coord z) p.hasFDerivAt
  exact (blocks coord).symm.toContinuousLinearMap.hasFDerivAt.comp z
    (k.comp z (blocks coord).toContinuousLinearMap.hasFDerivAt)

include h in
theorem block_det : (fderiv ℝ (change coord f) z).det = ∏ i, (d i).det := by
  rw [(block_diff coord f z d h).fderiv]
  exact (LinearMap.det_conj (ContinuousLinearMap.piMap d).toLinearMap
    (blocks coord).symm.toLinearEquiv).trans (LinearMap.det_pi (fun i => (d i).toLinearMap))

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.blocks
#print axioms XuGap.HeldChart.block_apply
#print axioms XuGap.HeldChart.change
#print axioms XuGap.HeldChart.change_apply
#print axioms XuGap.HeldChart.block_diff
#print axioms XuGap.HeldChart.block_det
