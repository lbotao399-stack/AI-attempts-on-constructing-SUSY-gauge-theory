import Mathlib

/-! Gram division (1) at the held level. The multilinear
coefficient contains the bra, the integration and the full ordered
sum at that degree. There is no replacement by a constant term. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : FormalMultilinearSeries ℂ E ℂ} {A B R : ℝ} {x y : E} {u v : ℂ}

theorem bra_factorial (t : ℝ) : HasSum (fun n : ℕ => t^n / (n.factorial:ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ t

theorem bra_bound (hR : 0 ≤ R) (hx : ‖x‖ ≤ R)
    (h : ∀ n, ‖p n‖ ≤ A * (B^n / (n.factorial:ℝ)))
    (s : HasSum (fun n => p n fun _ => x) u) : ‖u‖ ≤ A * Real.exp (B*R) := by
  refine s.norm_le_of_bounded ((bra_factorial (B*R)).mul_left A) fun n => ?_
  refine ((p n).le_opNorm_mul_pow_of_le ((pi_norm_const_le x).trans hx)).trans ?_
  refine (mul_le_mul_of_nonneg_right (h n) (pow_nonneg hR n)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem bra_insertion (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (h : ∀ n, ‖p n‖ ≤ A * (B^n / (n.factorial:ℝ))) (n : ℕ) :
    ‖(p n) (fun _ => x) - (p n) (fun _ => y)‖ ≤
      A * (B^n / (n.factorial:ℝ)) * n * R^(n-1) * dist x y := by
  have hb : 0 ≤ A * (B^n / (n.factorial:ℝ)) := (norm_nonneg _).trans (h n)
  refine ((p n).norm_image_sub_le (fun _ => x) (fun _ => y)).trans ?_
  rw [Fintype.card_fin,dist_eq_norm]
  have hr : max ‖fun _ : Fin n => x‖ ‖fun _ : Fin n => y‖ ≤ R :=
    max_le ((pi_norm_const_le x).trans hx) ((pi_norm_const_le y).trans hy)
  have hd : ‖(fun _ : Fin n => x) - (fun _ : Fin n => y)‖ ≤ ‖x-y‖ := pi_norm_const_le (x-y)
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (h n) (by positivity))
    (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)) hd
    (norm_nonneg _) (by positivity)

#print axioms XuGap.SelectedSector.bra_factorial
#print axioms XuGap.SelectedSector.bra_bound
#print axioms XuGap.SelectedSector.bra_insertion
end XuGap.SelectedSector
