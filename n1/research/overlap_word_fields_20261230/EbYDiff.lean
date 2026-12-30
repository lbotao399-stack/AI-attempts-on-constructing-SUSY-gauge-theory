import EbYBlock
import EbYPower
import EbYRate
import EbWSums

/-! Stability of a shifted form and approximation in the quotient norm. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {E : I → T.U.smooth}
variable {B : T.U.BorelCalculus} {A : I → I → ℂ} {D : ℝ} {N : ℕ}

theorem gap (g : ShiftedWords B C E) (m : ℕ) (x : I →₀ ℂ) :
    Tendsto (fun n => size E (x - low (shift C (step n)) (m+1) x)) atTop (𝓝 0) := by
  have e := (step_zero.pow (m+1)).mul_const
    ‖(T.U.energy (m+1) (WordEstimate.read E x) : T.H)‖
  rw [zero_pow (Nat.succ_ne_zero m),zero_mul] at e
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) e
  rw [low,LinearMap.sub_apply,Module.End.one_apply,sub_sub_cancel]
  exact power B C E g (step n) (step_pos n) _ _

theorem fixed_diff (a : Sharp C E A D N) (n : ℕ) (x y u v : I →₀ ℂ) :
    ‖form A (shift C (step n) y) (shift C (step n) x) -
      form A (shift C (step n) v) (shift C (step n) u)‖ ≤
      D * (scale n ^ N)⁻¹ * size E (x-u) * size E y +
      D * (scale n ^ N)⁻¹ * size E u * size E (y-v) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (form A (shift C (step n) y) (shift C (step n) u)) _).trans ?_
  rw [← WordEstimate.sub_right,← WordEstimate.sub_left,← map_sub,← map_sub]
  exact add_le_add (a n _ _) (a n _ _)

#print axioms SlabTransfer.gap
#print axioms SlabTransfer.fixed_diff
end SlabTransfer
