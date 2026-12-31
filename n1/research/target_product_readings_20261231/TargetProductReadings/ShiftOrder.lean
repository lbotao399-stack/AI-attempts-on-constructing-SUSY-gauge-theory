import TargetProductReadings.Growth
import TargetProductReadings.Modulate

/-! Each Schwartz seminorm of a localized plane wave grows at most polynomially. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem jet_grows (P : X →L[ℝ] E) (n : ℕ) :
    Grows (fun ξ => ‖wavenumber P ξ‖^n) := by
  obtain ⟨C,hC,h⟩ := wavenumber_le P
  refine Grows.pow ?_ (fun _ => norm_nonneg _) n
  refine ⟨C,1,hC,fun ξ => (h ξ).trans ?_⟩
  rw [weight,pow_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC

theorem seminorm_shift (P : X →L[ℝ] E) (b : TestSpace X) (hb : HasCompactSupport b)
    (r n : ℕ) : Grows (fun ξ => SchwartzMap.seminorm ℂ r n (shifted P b hb ξ)) := by
  let M (i : ℕ) (ξ : E) :=
    (n.choose i : ℝ) * SchwartzMap.seminorm ℂ r i b * ‖wavenumber P ξ‖^(n-i)
  have hp (i) (ξ) : 0 ≤ M i ξ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (by positivity)
  have hg (i) : Grows (M i) :=
    (grows_const _).mul (jet_grows P (n-i)) (fun _ => by positivity)
  apply (grows_sum (Finset.range (n+1)) (F := M) (fun i _ => hg i)).dom
  intro ξ
  refine SchwartzMap.seminorm_le_bound ℂ r n _ (Finset.sum_nonneg fun i _ => hp i ξ) fun x => ?_
  have ht := norm_iteratedFDeriv_mul_le (b.smooth ⊤) (smooth_character P ξ) x
    (n := n) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg x) r)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc,mul_left_comm (‖x‖^r) (n.choose i : ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ r i b x)
    (Nat.cast_nonneg _)) (jet_character P ξ x (n-i)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))

end
end TargetReconstruction.UniformOrder
