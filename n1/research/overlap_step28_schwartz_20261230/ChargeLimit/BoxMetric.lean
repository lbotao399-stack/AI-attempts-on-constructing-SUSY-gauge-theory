import ChargeLimit.GasModel
import ChargeLimit.HaarUniform

/-! The sup chart and inverse both have a uniform modulus on products of arbitrarily many links. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

lemma inverse_scale :
    ∃ b : ℝ, 0 < b ∧ ∀ {E : Type} [Fintype E] (x : Links E) (ρ : ℝ),
      0 < ρ → ρ ≤ 1 → dist x 1 ≤ b*ρ → ‖get x‖ ≤ ρ := by
  obtain ⟨P⟩ := Chart.Coordinates.patch (show (0:ℝ) < 1 by norm_num)
  let b := min (P.width/2) (1/P.C)
  refine ⟨b,lt_min (half_pos P.pos) (div_pos one_pos P.large),?_⟩
  intro E _ x ρ hr hs hx
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  have ht : chord (x i) ≤ b*ρ := by
    rw [← Asymptotic.chord_eq]
    exact (dist_le_pi_dist x 1 i).trans hx
  have he : b*ρ < P.width := (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans_lt
    ((mul_le_of_le_one_right (half_pos P.pos).le hs).trans_lt (half_lt_self P.pos))
  have hl : P.C*b ≤ 1 := (le_div_iff₀' P.large).mp (min_le_right _ _)
  have hd := (P.read _ (ht.trans_lt he)).2.2.trans (mul_le_mul_of_nonneg_left ht P.large.le)
  rw [← mul_assoc] at hd
  exact hd.trans (mul_le_of_le_one_left hr.le hl)

lemma forward_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [Fintype E] (u : Space E), ‖u‖ ≤ 1 →
      dist (put u) 1 ≤ C * ‖u‖ := by
  obtain ⟨C,hC,h⟩ := Chart.Coordinates.bounded 1
  refine ⟨C,hC,?_⟩
  intro E _ u hu
  refine (dist_pi_le_iff (mul_nonneg hC.le (norm_nonneg _))).mpr fun i => ?_
  have he := h (u i) 0 ((norm_le_pi_norm _ i).trans hu) (by simp)
  rw [Chart.link_zero,sub_zero] at he
  rw [Pi.one_apply,Asymptotic.chord_eq]
  exact he.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) hC.le)

end ChargeLimit.Saddle
