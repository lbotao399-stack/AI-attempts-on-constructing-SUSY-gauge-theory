import ChargeLimit.ShellLocal
import ChargeLimit.EquationCompare

/-! The backward term in the divergence costs one lattice spacing.
No Wick correction remains on either of the two current insertions. -/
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

open LatticeWard (Admissible Current divergence pair)
open Center (convertRaw remote)
variable {J : Current N}

theorem Local.undo_div (hl : Local J) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (hf : Far x y m) (hm : 1 < m) (α : Fin 4) (U : GaugeField (N*2)) :
    undo N (ext Z l y U * divergence J x α U) = letters Z l y U * divergence J x α U := by
  have h₁ := Center.ext_remote Z l (hf.away (by omega)) U
  have h₂ (μ : Fin 4) := Center.ext_remote Z l (backward hf hm μ) U
  have he : convertRaw N (letters Z l y U * divergence J x α U) =
      ext Z l y U * divergence J x α U := by
    simp only [divergence,Finset.mul_sum,mul_sub,map_sum,map_sub,Center.ext]
    exact Finset.sum_congr rfl fun μ _ => congrArg₂ (· - ·) (hl _ μ α U _ h₁)
      (hl _ μ α U _ (h₂ μ))
  rw [← he,Center.inverse]

theorem raw_break (hj : Admissible J) (u v : ℂ) (β : ℝ) (hc : IsCutoff κ)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (hy : ∀ j, x ≠ y j) (α : Fin 4) :
    pair β κ (letters Z l y) (Equation.breaking u v β hc J x α) =
      -((β/4:ℂ) * pair β κ (letters Z l y) (divergence J x α)) := by
  have hs := LatticeWard.smooth_letters Z l y
  have h := (Equation.balance hs hj u v β hc x α).2
  have q : Equation.variation u v β x α (letters Z l y) = fun _ => 0 := by
    funext U
    simp [Equation.literal,Equation.spin_away Z l hy,Equation.remote_forward Z l hy]
  rw [q,LatticeWard.expect_zero,← (LatticeWard.current_term hs hj β hc x α).2] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)

end ChargeLimit.Separated
