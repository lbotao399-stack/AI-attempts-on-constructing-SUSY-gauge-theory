import TargetUniformOrder.Forms

/-! The exact finite lattice correlation as a linear map of the test. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

def latticeForm {k : ℕ} (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field) :
    ArrayForm (Fin k → Space) := fun m n => {
  toFun := fun f => latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f
  map_add' := by
    intro f g
    unfold latticeCorrelation
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [add_apply,mul_add,add_mul]
  map_smul' := by
    intro z f
    unfold latticeCorrelation
    rw [RingHom.id_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [smul_apply,smul_eq_mul,smul_eq_mul]
    ring
}

end
end TargetReconstruction.UniformOrder
