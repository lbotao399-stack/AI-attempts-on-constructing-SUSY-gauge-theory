import ChargeLimit.FreeGramNear

/-! Absolute convergence and the mass-one approximation estimate. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

variable {ε : ℝ}

def smear (g : Test) : Matrix Cube.Input Cube.Input ℂ :=
  Matrix.of fun a b => ∫ p, Free.weight g p * gram (Born.sep p) a b

lemma integrable (hg : Free.Probe g) (a b : Cube.Input) :
    Integrable (fun p => Free.weight g p * gram (Born.sep p) a b) :=
  Born.integrable_piece hg (fun _ hp => (Free.weight_continuous g).continuousAt.mul
    ((cont (Born.sep_ne hg hp) a b).comp Born.sep.continuous.continuousAt))
    (fun _ hp => by rw [Free.weight_support hp,zero_mul])

lemma mass_one (hg : Near g ε) : (∫ p, Free.weight g p) = 1 := by
  have hr : (∫ y, reflect g y) = 1 := by
    rw [← theta.measurePreserving.integral_comp theta.toHomeomorph.measurableEmbedding]
    simp_rw [reflect_apply,theta_twice,integral_conj,hg.mass,map_one]
  rw [Measure.volume_eq_prod Space Space]
  exact (integral_prod_mul (μ:=volume) (ν:=volume) (⇑(reflect g)) (⇑g)).trans
    (by rw [hr,hg.mass,one_mul])

lemma mass_norm (hg : Near g ε) : (∫ p, ‖Free.weight g p‖) = 1 := by
  have hi : Integrable (Free.weight g) :=
    Born.integrable_piece hg.toProbe (fun _ _ => (Free.weight_continuous g).continuousAt)
      (fun _ hp => Free.weight_support hp)
  have h (p) : ‖Free.weight g p‖ = (Free.weight g p).re := by
    rw [Free.weight,reflect_apply,hg.value (theta p.1),hg.value p.2]
    simp [abs_of_nonneg (hg.nonneg _)]
  simp_rw [h]
  exact (show (∫ p, (Free.weight g p).re) = (∫ p, Free.weight g p).re from
    integral_re hi).trans (by rw [mass_one hg,Complex.one_re])

theorem estimate (hg : Near g ε) (a b : Cube.Input) :
    ‖smear g a b - diag a b‖ ≤ ε := by
  have hi : Integrable (Free.weight g) :=
    Born.integrable_piece hg.toProbe (fun _ _ => (Free.weight_continuous g).continuousAt)
      (fun _ hp => Free.weight_support hp)
  have hd : (∫ p, Free.weight g p * diag a b) = diag a b := by
    rw [integral_mul_const,mass_one hg,one_mul]
  rw [smear,Matrix.of_apply,← hd,← integral_sub (integrable hg.toProbe _ _) (hi.mul_const _)]
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const ε) ?_).trans ?_
  · filter_upwards with p
    rw [← mul_sub,norm_mul]
    by_cases hp : p ∈ Free.region g
    · exact mul_le_mul_of_nonneg_left (hg.estimate p hp _ _) (norm_nonneg _)
    rw [Free.weight_support hp,norm_zero,zero_mul,zero_mul]
  rw [integral_mul_const,mass_norm hg,one_mul]

end ChargeLimit.FreeGram
