import XuGap.ActualU2FlatInvertibility
import SeaDisk.TraceNorm

/-! A quantitative perturbation estimate for powers of two contractions. No commutation of the matrices is needed. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical

theorem pow_cost (h : ‖A‖ ≤ r) (k : ℕ) :
    ‖A^k‖ ≤ r^k := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _)

theorem diff_cost (h : ‖A‖ ≤ r) (e : ‖B‖ ≤ r) (p : 0 < r) (k : ℕ) :
    ‖A^k-B^k‖ ≤ (k:ℝ)*r^k*(‖A-B‖/r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show A^k*A - B^k*B = A^k*(A-B)+(A^k-B^k)*B by
      rw [mul_sub,sub_mul]; abel]
    refine (norm_add_le _ _).trans ?_
    have a := (norm_mul_le (A^k) (A-B)).trans (mul_le_mul_of_nonneg_right
      (pow_cost h k) (norm_nonneg _))
    have b := (norm_mul_le (A^k-B^k) B).trans
      (mul_le_mul ih e (norm_nonneg _) (by positivity))
    refine (add_le_add a b).trans_eq ?_
    rw [Nat.cast_succ,pow_succ]
    field_simp
    ring

theorem cost_sum (p : 0 < r) (a : r < 1) (δ : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ)*r^k*(δ/r)) (δ/(1-r)^2) := by
  have t := (hasSum_coe_mul_geometric_of_norm_lt_one (r:=r)
    (by rw [Real.norm_eq_abs,abs_of_pos p]; exact a)).mul_right (δ/r)
  convert t using 1
  field_simp [(sub_pos.mpr a).ne']
  ring

#print axioms LinkVolume.pow_cost
#print axioms LinkVolume.diff_cost
#print axioms LinkVolume.cost_sum

end LinkVolume
end
