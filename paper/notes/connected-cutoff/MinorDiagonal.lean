import YM.CF.Fock.PfMinor

/-! # The square of a principal minor is bounded by a Gram minor -/
namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {n : Type*} [LinearOrder n] [Fintype n]

theorem minor_diagonal (A : Op n) (s : Finset n) :
    ‖quant A s s‖^2 ≤ (quant (star A * A) s s).re := by
  rw [quant_mul,quant_star,Matrix.mul_apply,Complex.re_sum]
  have eq (t : Finset n) :
      (star (quant A) s t * quant A t s).re = ‖quant A t s‖^2 := by
    rw [Matrix.star_apply,Complex.star_def,← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  simp_rw [eq]
  exact Finset.single_le_sum (f:=fun t => ‖quant A t s‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ s)

end
end Paper.Occupied
