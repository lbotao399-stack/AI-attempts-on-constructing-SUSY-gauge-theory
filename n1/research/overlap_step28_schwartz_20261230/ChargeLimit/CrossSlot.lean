import ChargeLimit.CrossColor
import ChargeLimit.CenterSpinSlot

/-! The clover slot has a linear bound in the bare coupling.
The remaining spin constant uses only fixed entries of the Clifford matrices. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

def gammaCost (α s : Fin 4) :=
  1/2 * ∑ i, ∑ j, (1/1000:ℝ) * ‖(gamma i * gamma j) α s‖

lemma gammaCost_nonneg (α s : Fin 4) : 0 ≤ gammaCost α s :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (norm_nonneg _))

lemma slot_bound (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0)
    (x : Lattice N) (α s : Fin 4) (a : Fin 3) :
    ‖Center.slot β x α s a U‖ ≤ |β| * gammaCost α s := by
  rw [Center.slot,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    show ‖(2:ℂ)‖ = 2 by norm_num,gammaCost,← mul_assoc,mul_one_div]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (small hc hu (fineSite x) i j a) (norm_nonneg _)

end ChargeLimit.Cross
