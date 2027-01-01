import ChargeLimit.APNormalization

/-! Spherical annuli in the four-dimensional momentum space. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

def region (R : ℝ) : Set Space := {x | ‖x‖ ∈ Icc 1 R}

lemma mem : x ∈ region R ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R := Iff.rfl

lemma nonzero (h : x ∈ region R) : ‖x‖ ≠ 0 :=
  (zero_lt_one.trans_le (mem.mp h).1).ne'

lemma closed (R : ℝ) : IsClosed (region R) :=
  isClosed_Icc.preimage continuous_norm

lemma compact (R : ℝ) : IsCompact (region R) := by
  apply (isCompact_closedBall (0:Space) R).of_isClosed_subset (closed R)
  intro x h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (mem.mp h).2

lemma meas (R : ℝ) : MeasurableSet (region R) := (closed R).measurableSet

lemma finrank : Module.finrank ℝ Space = 4 := by simp [Paper.Space]

lemma volume_unit : volume.real (ball (0:Space) 1) = Real.pi^2/2 := by
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even (k:=2) finrank]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^2/2)]

lemma integral_radial (R : ℝ) (f : ℝ → ℝ) :
    ∫ x in region R, f ‖x‖ = 2 * Real.pi ^ 2 * ∫ r in Icc (1:ℝ) R, r^3 * f r := by
  have he : (region R).indicator (fun x => f ‖x‖) =
      fun x => (Icc (1:ℝ) R).indicator f ‖x‖ := by
    funext x
    simp [region,Set.indicator]
  rw [← integral_indicator (meas R),he,integral_fun_norm_addHaar volume,
    finrank,volume_unit]
  have hh : (fun r : ℝ => r^(4-1) • (Icc (1:ℝ) R).indicator f r) =
      (Icc (1:ℝ) R).indicator (fun r => r^3 * f r) := by
    funext r
    by_cases hr : r ∈ Icc (1:ℝ) R <;> simp [hr]
  rw [hh,setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr
    (show Icc (1:ℝ) R ⊆ Ioi 0 from fun _ h => zero_lt_one.trans_le h.1)]
  simp only [nsmul_eq_mul,smul_eq_mul]
  push_cast
  ring

end ChargeLimit.Annulus
