import ChargeLimit.CubeEstimate

/-! A summation estimate simultaneously in the mesh and the physical
period. Constants use the same joint test at all lattice sizes. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}


def degree (k : ℕ) := Module.finrank ℝ (Points k) + 1

def decay (x : Points k) : ℝ := ((1+‖x‖)^degree k)⁻¹

theorem decay_integrable (k : ℕ) : Integrable (decay (k:=k)) := by
  have hi := integrable_one_add_norm (E:=Points k) (μ:=volume) (r:=(degree k:ℝ))
    (by unfold degree; exact_mod_cast Nat.lt_succ_self _)
  refine hi.congr (Eventually.of_forall fun x => ?_)
  dsimp [decay]
  rw [Real.rpow_neg (by positivity)]
  norm_cast

def mass (k : ℕ) := ∫ x : Points k, decay x

lemma mass_nonneg (k : ℕ) : 0 ≤ mass k := integral_nonneg fun _ => by unfold decay; positivity

theorem integrable (f : 𝓢(Points k,ℂ)) : Integrable f := by
  refine ((decay_integrable k).const_mul (bound k (degree k) 0 f)).mono'
    f.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  simpa only [add_zero] using value_bound (degree k) 0 f x

theorem estimate (N : ℕ+) (j : ℕ) (f : 𝓢(Points k,ℂ))
    (ha : 0 < a) (hu : a ≤ 1) :
    ‖quadrature N a f - ∫ x, f x‖ ≤
      meshError N a (degree k) j * bound k (degree k) j f * mass k := by
  rw [quadrature,← step_integral ha,
    ← integral_sub (step_integrable _ _) (integrable f),mass,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((decay_integrable _).const_mul _)
    (Eventually.of_forall fun x => ?_)
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact pointwise N _ j f ha hu x

end ChargeLimit.Cubes
