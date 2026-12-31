import ChargeLimit.ShellSmear

/-! In the Ward normalization the absolute bare coupling cancels
from the spin bound. For the link bound use only β ≥ 1. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

open Cubes (sample degree Controls)
open Finite (MatrixZ)
open Center (product read ext)
variable {Z : MatrixZ} {l : Fin k → Paper.Field} {β : ℝ} {κ : SU2 → ℝ}
  {K : Set (Points (k+1))} {e : Option Bool} {w : Fin (k+1) → Lattice N}

def ward (β a : ℝ) := (4/(β:ℂ)) * (a:ℂ)⁻¹

def allowance (u v : ℂ) (N : ℕ+) (a β : ℝ) (κ : SU2 → ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (α : Fin 4) :=
  4*a⁻¹ * (‖u‖ * linkBill N β κ Z l α +
    ‖v‖ * (ScalarMass.cost N β κ k * S α 1 Z l))

lemma spin_scale (N : ℕ+) (β : ℝ) (κ : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (α : Fin 4) :
    spinBill N β κ Z l α = |β| * (ScalarMass.cost N β κ k * S α 1 Z l) := by
  unfold spinBill S Cross.spinCost
  rw [abs_one]
  ring

theorem scale_bound (u v : ℂ) (N : ℕ+) (ha : 0 < a) (hb : 1 ≤ β) (hc : IsCutoff κ)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (α : Fin 4) :
    ‖ward β a‖ * amount u v N β κ Z l α ≤ allowance u v N a β κ Z l α := by
  have hβ := zero_lt_one.trans_le hb
  have hl := mul_nonneg (ScalarMass.cost_nonneg N β hc (k+1)) (L_nonneg α Z l)
  have he : 0 ≤ linkBill N β κ Z l α := hl
  rw [ward,norm_mul,norm_div,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hβ,
    show ‖(4:ℂ)‖ = (4:ℝ) by norm_num,amount,spin_scale,abs_of_pos hβ,allowance]
  refine le_trans ?_ (le_of_eq (show (4/β*a⁻¹)*(β*(‖u‖ * linkBill N β κ Z l α +
      ‖v‖ * (ScalarMass.cost N β κ k * S α 1 Z l))) = _ by field_simp))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add β,← mul_assoc ‖v‖,mul_comm ‖v‖ β,mul_assoc β ‖v‖]
  exact add_le_add (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) he) hb) le_rfl

end ChargeLimit.Separated
