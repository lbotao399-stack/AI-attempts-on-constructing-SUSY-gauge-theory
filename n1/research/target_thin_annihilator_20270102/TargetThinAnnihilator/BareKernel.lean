import TargetThinAnnihilator.Clean
import TargetThinGluino.Rate
import TargetThinGluino.Metric

/-! Physical coefficient estimate for the edges lost from the original Gaussian. The spin permutation costs exactly one. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
theorem skew_charge (i j : Component N) : charge N i j = -charge N j i :=
  congrArg (fun M : FieldOp N => M j i) charge_transpose

theorem kernel_norm (U : Links N) (i j : Component N) :
    ‖(charge N * dirac U) i j‖ = ‖dirac U (partner i) j‖ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (partner i)]
  · rw [skew_charge i, norm_mul, norm_neg, charge_norm, one_mul]
  · intro k _ hk
    rw [skew_charge i, charge_unique hk, neg_zero, zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem kernel_decay (hc : IsCutoff c) (U : Links N) (hu : wilsonWeight β c U ≠ 0)
    (i j : Component N) :
    ‖(charge N * dirac U) i j‖ ≤ penalty (distance i.1 j.1) := by
  rw [kernel_norm]
  refine le_min (dirac_entry U _ _) ?_
  exact (step02 (opposite N) (fermionLinks U)
    ((step03.2.2.1 β c hc).1 U hu)).2.2.2.2 (partner i) j

theorem self_dist (x : Lattice N) : distance x x = 0 := by
  have h : (Finset.univ.sup fun _ : Fin 4 => (0:ℕ)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  simp [distance, h]

theorem dist_swap (x y : Lattice N) : distance x y = distance y x := by
  exact le_antisymm (by simpa only [self_dist, add_zero] using dist_chain x y y)
    (by simpa only [self_dist, add_zero] using dist_chain y x x)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.skew_charge
#print axioms TargetThinAnnihilator.kernel_norm
#print axioms TargetThinAnnihilator.kernel_decay
#print axioms TargetThinAnnihilator.self_dist
#print axioms TargetThinAnnihilator.dist_swap
