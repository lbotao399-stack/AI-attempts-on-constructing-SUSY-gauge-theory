import ChargeLimit.AnnRegion

/-! Borderline radial integral and continuous angular moment densities. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

def radial (x : Space) := 1 / ‖x‖^4
def moment (n : ℕ) (v x : Space) := ⟪x,v⟫_ℝ^n / ‖x‖^(n+4)
def coord (n : ℕ) (i : Fin 4) (x : Space) := x i ^ n / ‖x‖^(n+4)
def mixed (i j : Fin 4) (x : Space) := x i ^ 2 * x j ^ 2 / ‖x‖^8
def axis (i : Fin 4) : Space := EuclideanSpace.single i 1

lemma radial_int (R : ℝ) : IntegrableOn radial (region R) := by
  refine ContinuousOn.integrableOn_compact (compact _) fun x hx => ?_
  exact (continuousAt_const.div (continuousAt_id.norm.pow _) (pow_ne_zero _ (nonzero hx))).continuousWithinAt

lemma moment_int (R : ℝ) (n : ℕ) (v : Space) : IntegrableOn (moment n v) (region R) := by
  refine ContinuousOn.integrableOn_compact (compact _) fun x hx => ?_
  have hp := nonzero hx
  exact (show ContinuousAt (moment n v) x by unfold moment; fun_prop (disch:=positivity)).continuousWithinAt

lemma mixed_int (R : ℝ) (i j : Fin 4) : IntegrableOn (mixed i j) (region R) := by
  refine ContinuousOn.integrableOn_compact (compact _) fun x hx => ?_
  have hp := nonzero hx
  exact (show ContinuousAt (mixed i j) x by unfold mixed; fun_prop (disch:=positivity)).continuousWithinAt

lemma radial_log (hr : 1 ≤ R) :
    ∫ x in region R, radial x = 2 * Real.pi^2 * Real.log R := by
  rw [show radial = (fun x : Space => (fun r : ℝ => 1/r^4) ‖x‖) from rfl,
    integral_radial]
  congr 1
  calc
    _ = ∫ r in Icc (1:ℝ) R, r⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r h
      have hp : 0 < r := zero_lt_one.trans_le h.1
      field_simp
    _ = Real.log R := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
        integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hr),div_one]

end ChargeLimit.Annulus
