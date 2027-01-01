import ChargeLimit.AnnReflection

/-! Polarizing the fourth moment along two orthogonal directions. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

lemma axis_orthogonal (e : i ≠ j) : ⟪axis i,axis j⟫_ℝ = 0 := by
  rw [axis_dot,axis]
  exact (PiLp.single_apply 2 ℝ i (1:ℝ) j).trans (if_neg e.symm)

lemma scaled (R : ℝ) {v : Space} (h : ‖v‖^2 = 2) (i : Fin 4) :
    (∫ x in region R, moment 4 v x) = 4 * ∫ x in region R, coord 4 i x := by
  have hv : ‖v‖ = ‖Real.sqrt 2 • axis i‖ := by
    rw [norm_smul,axis_norm,Real.norm_eq_abs,mul_one,abs_of_nonneg (by positivity)]
    rw [← h,Real.sqrt_sq (norm_nonneg _)]
  rw [isotropic R _ hv,← integral_const_mul]
  refine setIntegral_congr_fun (meas _) fun x _ => ?_
  rw [moment,real_inner_smul_right,axis_dot,mul_pow,
    show (Real.sqrt 2)^4 = 4 by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num,
    coord]
  ring

lemma polarization (i j : Fin 4) (x : Space) :
    moment 4 (axis i + axis j) x + moment 4 (axis i - axis j) x =
      2 * coord 4 i x + 2 * coord 4 j x + 12 * mixed i j x := by
  simp only [moment,inner_add_right,inner_sub_right,axis_dot,coord,mixed]
  ring

lemma cross (R : ℝ) (e : i ≠ j) :
    (∫ x in region R, mixed i j x) = (∫ x in region R, coord 4 i x) / 3 := by
  have hp := scaled R (v:=axis i + axis j) (by
    rw [norm_add_sq_real,axis_norm,axis_norm,axis_orthogonal e]; norm_num) i
  have hm := scaled R (v:=axis i - axis j) (by
    rw [norm_sub_sq_real,axis_norm,axis_norm,axis_orthogonal e]; norm_num) i
  have he := congrArg (fun f : Space → ℝ => ∫ x in region R, f x) (funext (polarization i j))
  have hi := (coord_int R i 4).const_mul 2
  have hj := (coord_int R j 4).const_mul 2
  have hij : IntegrableOn (fun x => 2 * coord 4 i x + 2 * coord 4 j x) (region R) := hi.add hj
  change (∫ x in region R, moment 4 _ x + moment 4 _ x) =
    ∫ x in region R, 2 * coord 4 i x + 2 * coord 4 j x + 12 * mixed i j x at he
  rw [integral_add (moment_int _ _ _) (moment_int _ _ _),
    integral_add hij ((mixed_int R i j).const_mul 12),integral_add hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul,hp,hm,identical R 4 j i] at he
  linarith

end ChargeLimit.Annulus
