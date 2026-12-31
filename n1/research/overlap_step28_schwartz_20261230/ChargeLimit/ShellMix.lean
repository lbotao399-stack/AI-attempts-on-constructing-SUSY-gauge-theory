import ChargeLimit.ShellFinite
import ChargeLimit.EquationAux

/-! Arbitrary complex coefficients, applied before taking the
expectation. Preserve integrability of each centered contribution. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Separated
open Finite (MatrixZ letters)
open Center (undo ext product selectPart read)
open Cross (Small Far linkCost spinCost)
open Tail (ray)
open ScalarMass (Priced)
variable {N : ℕ+} {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k m : ℕ}
  {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open Equation (Mark)
variable {O A B : Mark N} {d e : ℝ}

lemma mix_eq (u v : ℂ) (O A B : Mark N) :
    (fun U => undo N (product O (Equation.mix u v A B) U)) =
      (fun U => u • undo N (product O A U) - (-v) • undo N (product O B U)) := by
  funext U
  simp only [Center.product,Equation.mix,mul_add,mul_smul_comm,map_add,map_smul,neg_smul,
    sub_neg_eq_add]

theorem combo (u v : ℂ) (ha : Small β κ (product O A) d) (hb : Small β κ (product O B) e) :
    Small β κ (product O (Equation.mix u v A B)) (‖u‖ * d + ‖v‖ * e) := by
  have h₁ := ha.valid
  have h₂ := hb.valid
  unfold Center.Valid at h₁ h₂
  constructor
  · rw [Center.Valid,mix_eq]
    exact (h₁.scale u).sub (h₂.scale (-v))
  rw [Center.read,mix_eq,LatticeWard.expect_sub (h₁.scale u) (h₂.scale (-v)),
    LatticeWard.expect_scale,LatticeWard.expect_scale,neg_mul,sub_neg_eq_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha.bound (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hb.bound (norm_nonneg _))

end ChargeLimit.Separated
