import ChargeLimit.BornPotential

/-! Spin and Maxwell propagators from the same harmonic function.
The spin kernel is a fundamental-solution expression off the origin.
No distributional normalization at the origin is needed here. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube
variable {x : Space} {μ i k : Fin 4}

theorem trace_H (hx : x ≠ 0) : ∑ i, H x i i = 0 := by
  have e (i : Fin 4) : H x i i =
      (1 - (4 / radius x) * (coord x i * coord x i)) / radius x ^ 2 := by
    rw [H,delta,if_pos rfl]
    ring
  simp_rw [e]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,← radius_eq,
    div_mul_cancel₀ _ (radius_ne hx)]
  norm_num

theorem harmonic (hx : x ≠ 0) :
    ∑ i, partialAt i (partialAt i (rad 1)) x = 0 := by
  have he := trace_H hx
  simp_rw [from_potential hx] at he
  rw [← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem spin_gradient (hx : x ≠ 0) :
    spinLine x = -(1/2:ℂ) • ∑ i, partialAt i (rad 1) x • gamma i := by
  unfold spinLine slash
  simp only [Finset.smul_sum,smul_smul,potential_deriv hx]
  exact Finset.sum_congr rfl fun i _ => by congr 1; ring

lemma spin_deriv (hx : x ≠ 0) (μ : Fin 4) :
    fderiv ℝ spinLine x (unit μ) = ∑ i, H x μ i • gamma i := by
  have he : spinLine = fun y => ∑ i, (coord y i * rad 2 y) • gamma i := by
    ext y a b
    simp [spinLine,slash,Finset.mul_sum,Matrix.sum_apply,smul_eq_mul,mul_comm,
      mul_assoc]
  rw [he,fderiv_fun_sum (fun i _ =>
    (((coord_smooth i).contDiffAt.mul (rad_smooth hx 2)).differentiableAt
      (by simp)).smul_const (gamma i)),_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_smul_const (((coord_smooth i).contDiffAt.mul (rad_smooth hx 2)).differentiableAt
      (by simp)),← coord_deriv hx]
  rfl

end ChargeLimit.Born
