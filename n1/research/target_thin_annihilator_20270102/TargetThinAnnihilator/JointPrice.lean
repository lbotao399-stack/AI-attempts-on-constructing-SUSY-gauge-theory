import TargetThinAnnihilator.JointError

/-! The right hand side uses the same original vacuum for every order, including the probes which join different marked blocks. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
    (F : α → Observable N) (w : List α) (L R : Observable N)
open TargetThinVolume

theorem allowance_mul (m : ℕ) (b : ℝ) (B : ℕ → ℝ) (Z : ℝ) :
    allowance m b (fun k => B k * Z) = allowance m b B * Z := by
  simp only [allowance, Finset.sum_mul, mul_assoc]

theorem original_price (hc : IsCutoff c) {r : ℕ} (hr : 0 < r)
    (hw : w.Pairwise (clearance t x r)) (hs : clearWord t x F w L R β c)
    (hF : ∀ a ∈ w, Tame (F a)) (hL : Tame L) (hR : Tame R)
    {B : ℕ → ℝ}
    (hv : ∀ k, 1 ≤ k → 2*k ≤ (marked t x w).card → ∀ l, orders (marked t x w) k l →
      variation β c (fun U => word l * originalProduct F w L R U) ≤ B k * ‖vacuum N β c‖) :
    ‖expectation β c (reducedProduct t x F w L R) -
      expectation β c (originalProduct F w L R)‖ ≤
    allowance (marked t x w).card (penalty r) B := by
  have h := joint_error t x F w L R hc hr hw hs hF hL hR
    (B := fun k => B k * ‖vacuum N β c‖) hv
  rw [allowance_mul] at h
  change ‖latticeIntegral β c _ / vacuum N β c -
    latticeIntegral β c _ / vacuum N β c‖ ≤ _
  rw [← sub_div, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (vacuum_ne N β hc))).mpr h

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.allowance_mul
#print axioms TargetThinAnnihilator.original_price
